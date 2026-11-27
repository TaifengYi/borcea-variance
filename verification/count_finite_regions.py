"""Recount the terminal regions in the centroid proof for degrees 4--299.

Run with Python 3.8 or later. With no argument the script reads the project
containing this file. Alternatively pass a project directory or the Lean
supplement ZIP. It only reads the sources.

Each terminal node of a geometric subdivision counts once. Two terminal
nodes using the same arithmetic witness count twice. A subdivision serving
an entire degree interval counts once. The count excludes quadrature panels,
auxiliary coefficient or energy estimates, and the endpoint proof.
"""

import argparse
import re
from pathlib import Path
from zipfile import ZipFile


EXPECTED = {
    (4, 6): 113253,
    (7, 23): 1103331,
    (24, 37): 154778,
    (38, 99): 109003,
    (100, 299): 19039,
}

# Both syntax macros expand postfix words into binary trees. A split names
# its axis. All remaining words encode leaves (possibly repeated witnesses).
TREE = re.compile(
    r"\bdef\s+(\w+)\s*:\s*(?:FiniteCells\.)?Tree\s*:=\s*"
    r"(lowDegreeTree|centroidTree)%\s*((?:\"[^\"]*\"\s*)+)"
)
LEAF = re.compile(r"\d+|[FJC]")


def tree_leaves(macro, text):
    axes = {"a", "r", "s", "m"} if macro == "lowDegreeTree" else {"a", "r", "s"}
    leaves = 0
    depth = 0
    for word in re.findall(r'[^"\s]+', text):
        if word in axes and depth >= 2:
            depth -= 1
        elif LEAF.fullmatch(word):
            depth += 1
            leaves += 1
        else:
            raise ValueError(f"invalid {macro} subdivision at {word!r}")
    if depth != 1:
        raise ValueError(f"incomplete {macro} subdivision")
    return leaves


def count(read_source, files, select=None, expected_trees=None):
    leaves = 0
    trees = 0
    for name in files:
        for decl, macro, postfix in TREE.findall(read_source(name)):
            if select is None or decl == select:
                leaves += tree_leaves(macro, postfix)
                trees += 1
    if not trees or (expected_trees is not None and trees != expected_trees):
        raise ValueError(f"unexpected tree count {trees} in {files}")
    return leaves


def imported_parts(read_source, assembly, directory, prefix):
    pattern = rf"^import Borcea\.{directory}\.({prefix}\d+)$"
    return [f"{directory}/{group}" for group in re.findall(pattern, read_source(assembly), re.M)]


def covers(read_source):
    """Yield the first degree served by each final certificate and its size."""
    for degree, directory, assembly, prefix in [
        (4, "QuarticScalarData", "QuarticScalarData/Complete", "Batch"),
        (5, "FiveScalar", "FiveScalar/CompleteGrouped", "Group"),
    ]:
        yield degree, count(read_source, imported_parts(read_source, assembly, directory, prefix))

    # The first 114 sextic tiles use SixScalar. The last 107 use FastSixTail.
    sextics = imported_parts(read_source, "FastSixTail/CompleteStaged", "SixScalar", "Group")
    yield 6, count(read_source, sextics + ["FastSixTail/Geometry"])
    for n in range(7, 24):
        assembly = "SeventeenTenthsAll" if n < 20 else "SeventeenTenthsAssembly"
        match = re.search(rf"^import Borcea\.([a-zA-Z]+{n})\.Complete$", read_source(assembly), re.M)
        if match is None:
            raise ValueError(f"could not find the degree {n} assembly")
        yield n, count(read_source, [f"{match[1]}/Geometry"])
    for n in range(24, 38):
        directory = f"MiddlePanels{n}"
        # Stages 1--5 are inlined in the joined proof. Individual copies and
        # the local geometry lemmas often encode the same subdivision again.
        joined = "Complete" if n == 30 else "Remaining"
        yield n, count(read_source, [f"{directory}/Stage0", f"{directory}/{joined}"],
                       select="subdivision", expected_trees=6)

    # These are the certificates reached by SeventeenTenthsFinite and
    # SeventeenTenthsVerified. Each listed band is used only once.
    bridge_starts = {
        "Grid": [38],
        "Fixed": [39, 50, 53, 57],
        "Sums": [40, 41, 42, 44, 46, 48],
        "Boxes": [60, 61, 64, 68, 72, 78, 90, 110, 118],
    }
    for family, starts in bridge_starts.items():
        for n in starts:
            yield n, count(read_source, [f"RangeBridge{family}{n}"], expected_trees=2)
    for n in (100, 105, 125, 133, 145, 161):
        family = "Mesh" if n < 125 else "Fine"
        yield n, count(read_source, [f"Seventeen{family}{n}"], expected_trees=2)
    yield 179, count(read_source, ["SeventeenFiniteClosure179Low", "SeventeenFiniteClosure179High"],
                     expected_trees=2)
    for n in (180, 196, 221, 251):
        yield n, count(read_source, [f"CentroidSigned{n}"], expected_trees=1)
    yield 291, count(read_source, ["SeventeenFiniteClosureData"], select="degrees291to299Tree",
                     expected_trees=1)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("source", nargs="?", type=Path, default=Path(__file__).resolve().parents[1],
                        help="Lean project directory or supplement ZIP (default: project containing this script)")
    args = parser.parse_args()
    if args.source.is_dir():
        def read_source(name):
            return (args.source / "Borcea" / f"{name}.lean").read_text(encoding="utf-8")

        entries = list(covers(read_source))
    else:
        with ZipFile(args.source) as archive:
            def read_source(name):
                return archive.read(f"Borcea/{name}.lean").decode("utf-8").replace("\r\n", "\n")

            entries = list(covers(read_source))

    print("Degree range    Terminal regions")
    for (lo, hi), expected in EXPECTED.items():
        subtotal = sum(leaves for start, leaves in entries if lo <= start <= hi)
        print(f"{lo:>3}--{hi:<3}       {subtotal:>10,}")
        if subtotal != expected:
            raise SystemExit(f"count differs from manuscript for degrees {lo}--{hi}: expected {expected:,}")
    total = sum(leaves for _, leaves in entries)
    if total != sum(EXPECTED.values()):
        raise SystemExit(f"unexpected total {total:,}")
    print(f"  4--299       {total:>10,}")


if __name__ == "__main__":
    main()
