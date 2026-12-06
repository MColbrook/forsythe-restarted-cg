from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import json
import subprocess

root = Path.cwd()
loader = root / '.lake/read-small-modules.so'
primitive = """
Nat.add Nat.sub Nat.mul Nat.div Nat.mod Nat.pow Nat.gcd Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
""".split()

def compare(config_path):
    config = json.loads(Path(config_path).read_text())
    prefix = 'registry' if config_path == 'comparator.json' else Path(config_path).stem
    allowed = config['permitted_axioms']
    quot = ['Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind'] if 'Quot.sound' in allowed else []
    names = quot + config['theorem_names'] + allowed + primitive + config.get('definition_names', [])

    def export(module):
        output = Path('.lake/comparator-tmp') / f'{module}.checked.export'
        log = Path('.lake') / f'{module}-complete-export.log'
        args = [
            'lake', 'env', 'env', f'LD_PRELOAD={loader}',
            'GLIBC_TUNABLES=glibc.malloc.mmap_max=0:glibc.malloc.arena_max=1',
            'leanexport', module, '--', *names,
        ]
        with output.open('wb') as stream, log.open('wb') as errors:
            subprocess.run(args, stdout=stream, stderr=errors, check=True)
        print(f'{module}: {output.stat().st_size} bytes', flush=True)
        return output

    with ThreadPoolExecutor(max_workers=2) as executor:
        challenge, solution = executor.map(export, (config['challenge_module'], config['solution_module']))
    check_log = Path('.lake') / f'{prefix}-protected-comparator.log'
    args = [
        'lake', 'comparator', '--config', config_path,
        '--challenge-from-export', str(challenge),
        '--solution-from-export', str(solution),
    ]
    with check_log.open('wb') as stream:
        result = subprocess.run(args, stdout=stream, stderr=subprocess.STDOUT)
    print(check_log.read_text(), flush=True)
    result.check_returncode()

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Export and compare a selected Lean statement set.")
    parser.add_argument("configs", nargs="*", default=["comparator.json", "comparisons/all.json", "comparisons/krylov.json"])
    args = parser.parse_args()
    (root / ".lake/comparator-tmp").mkdir(parents=True, exist_ok=True)
    for config_path in args.configs:
        compare(config_path)
