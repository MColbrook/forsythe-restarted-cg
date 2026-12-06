#!/usr/bin/env python3
"""Compare the mathematical source of the registry challenge and solution."""

import difflib
import json
from pathlib import Path
import re


SCOPES = {
    "ForsythePalomar.classification": (
        "Signed convergence at restart lengths two and three, and diagonal "
        "counterexamples of dimension s + 4 at every restart length s >= 4."
    ),
    "ForsythePalomar.restartFourAndChebyshevLifts": (
        "The prescribed quartic CG trajectory with its spectral root "
        "boxes and positive Chebyshev lifts. The supplementary "
        "comparison covers the two prescribed contractions and their uniqueness."
    ),
}


def signature(source, path, name):
    short_name = name.rsplit(".", 1)[-1]
    match = re.search(rf"^theorem {short_name} :\n[\s\S]+? :=$", source, re.MULTILINE)
    if match is None:
        raise SystemExit(f"Could not find the statement of {name} in {path.name}.")
    return match


def statement_regions(path, names):
    source = path.read_text(encoding="utf-8")
    if not source.startswith("module\n"):
        raise SystemExit(f"{path.name} is missing its module header.")
    first, second = (signature(source, path, name) for name in names[:2])
    namespace = source.find("\nnamespace ForsythePalomar\n")
    polynomial = source.find("\nopen Polynomial\n", first.end())
    if not 0 <= namespace < first.start() < polynomial < second.start():
        raise SystemExit(f"Could not locate the two definition sections in {path.name}.")
    return source, {
        "Exact restarted CG definitions": source[namespace:first.start()],
        names[0]: first.group(),
        "Spectral and Chebyshev definitions": source[polynomial:second.start()],
        names[1]: second.group(),
        **{name: signature(source, path, name).group() for name in names[2:]},
    }


def main():
    root = Path(__file__).resolve().parents[1]
    config = json.loads((root / "comparator.json").read_text(encoding="utf-8"))
    names = tuple(config["theorem_names"])
    if names[:2] != tuple(SCOPES) or len(set(names)) != len(names):
        raise SystemExit("Missing or duplicate registry declarations.")

    challenge = root / (config["challenge_module"].replace(".", "/") + ".lean")
    solution = root / (config["solution_module"].replace(".", "/") + ".lean")
    challenge_source, challenge_regions = statement_regions(challenge, names)
    _, solution_regions = statement_regions(solution, names)
    imports = re.findall(r"^(?:public )?import (\S+)", challenge_source, re.MULTILINE)
    if imports != ["Mathlib"]:
        raise SystemExit("The standalone challenge must import only Mathlib.")
    holes = set(re.findall(r"^theorem (\w+)[\s\S]*?^  by sorry$", challenge_source, re.MULTILINE))
    if holes != {name.rsplit(".", 1)[1] for name in names}:
        raise SystemExit("The challenge declarations and comparator configuration differ.")
    line_count = len(challenge_source.splitlines())
    byte_count = challenge.stat().st_size
    if line_count > 1000 or byte_count > 100 * 1024:
        raise SystemExit(f"{challenge.name} exceeds Palomar's source size limits.")
    print(f"{challenge.name} contains {line_count} lines and {byte_count} bytes.")

    for label, expected in challenge_regions.items():
        actual = solution_regions[label]
        if expected != actual:
            diff = "\n".join(difflib.unified_diff(
                expected.splitlines(), actual.splitlines(),
                fromfile=challenge.name, tofile=solution.name, lineterm="",
            ))
            raise SystemExit(f"Source difference in {label}.\n{diff}")
        print(f"Exact source match for {label}.")
        if label in SCOPES:
            print(f"  {SCOPES[label]}")

    print("Run Lean Comparator for proof checking.")


if __name__ == "__main__":
    main()
