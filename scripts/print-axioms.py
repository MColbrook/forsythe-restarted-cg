#!/usr/bin/env python3
"""Print and check the axiom dependencies of every compared declaration."""

import argparse
import json
from pathlib import Path
import re
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("config", type=Path, nargs="?", default=Path("comparator.json"))
    args = parser.parse_args()
    config = json.loads(args.config.read_text(encoding="utf-8"))
    declarations = config.get("definition_names", []) + config["theorem_names"]
    permitted = set(config["permitted_axioms"])

    source = [
        "module",
        f'import {config["solution_module"]}',
        "set_option format.width 200",
        *(f"#print axioms {name}" for name in declarations),
    ]
    result = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input="\n".join(source) + "\n",
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        check=False,
    )
    print(result.stdout, end="")
    result.check_returncode()

    reported = {}
    for name, items in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", result.stdout):
        reported[name] = {item.strip() for item in items.split(",") if item.strip()}
    for name in re.findall(r"'([^']+)' does not depend on any axioms", result.stdout):
        reported[name] = set()

    for name in declarations:
        if name not in reported:
            raise SystemExit(f"Missing axiom report for {name}")
        extra = reported[name] - permitted
        if extra:
            raise SystemExit(f"{name} depends on disallowed axioms {sorted(extra)}")
    print(f"Checked axiom dependencies for {len(declarations)} declarations.")


if __name__ == "__main__":
    main()
