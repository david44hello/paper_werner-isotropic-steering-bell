#!/usr/bin/env python3
"""Export rational geometry without numerical trust."""
# version 0.10 - Reconstruct rational sites and three signed relabelings from the MIT data.
import argparse
import json
from pathlib import Path
from check_input import source, coordinate_data, SCALE, COUNT


def build():
    cert = source()
    sites, permutations = coordinate_data(cert["orbit_specs"])
    # Find a generating subset by adjoining permutations outside the current subgroup.
    identity = tuple(range(2*COUNT))
    generators, group = [], {identity}
    for perm in permutations:
        if perm in group:
            continue
        generators.append(perm)
        queue = list(group)
        while queue:
            member = queue.pop()
            for new in generators:
                candidate = tuple(new[idx] for idx in member)
                if candidate not in group:
                    queue.append(candidate)
                    group.add(candidate)
    if group != set(permutations):
        raise ValueError("incorrect generators")
    return dict(scale=SCALE,sites=sites[:COUNT],actions=[gen[:COUNT] for gen in generators])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--test",action="store_true")
    mode.add_argument("--write",type=Path)
    args = parser.parse_args()
    expected = json.dumps(build(),separators=(",",":"))+"\n"
    if args.test:
        if Path(__file__).with_name("geometry.json").read_text()!=expected:
            raise ValueError("mismatched geometry")
        print("rational coordinates and relabelings reproduced")
    else:
        with args.write.open("x") as output:
            output.write(expected)


if __name__ == "__main__":
    main()
