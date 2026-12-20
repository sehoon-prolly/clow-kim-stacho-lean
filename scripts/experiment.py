"""Check both bounds and the partition in Clow–Kim–Stacho, Theorem 1."""

import argparse
from itertools import combinations


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def peeling_order(neighbors):
    remaining = set(range(len(neighbors)))
    order = []
    while remaining:
        # Break degree ties by vertex label for reproducible witnesses.
        vertex = min(remaining, key=lambda v: (len(neighbors[v] & remaining), v))
        remaining.remove(vertex)
        order.append(vertex)
    return order


def induced_degeneracies(neighbors):
    """Compute the maximum induced minimum degree inside every vertex set."""
    values = {frozenset(): 0}
    for subset in subsets(range(len(neighbors))):
        if not subset:
            continue
        vertices = frozenset(subset)
        minimum = min(len(neighbors[v] & vertices) for v in vertices)
        # Every proper subset omits some v. Smaller sets are already computed.
        proper_max = max(values[vertices - {v}] for v in vertices)
        values[vertices] = max(minimum, proper_max)
    return values


def greedy(neighbors, order, d):
    selected = set()
    incoming = 0
    for v in order:
        earlier_selected = len(neighbors[v] & selected)
        if earlier_selected <= d:
            selected.add(v)
        else:
            incoming += earlier_selected
    return frozenset(selected), incoming


def check_graph(n, edges):
    neighbors = [set() for _ in range(n)]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)

    vertices = frozenset(range(n))
    degrees = induced_degeneracies(neighbors)
    degeneracy = degrees[vertices]

    # Compute each exact maximum independently of the greedy constructions.
    # At d >= n - 1 every vertex is selected. Include the empty graph at d = 0.
    alpha = [
        max(len(s) for s, degree in degrees.items() if degree <= d)
        for d in range(max(1, n))
    ]

    order = peeling_order(neighbors)
    later = {v: neighbors[v].intersection(order[i + 1:]) for i, v in enumerate(order)}
    if sorted(order) != list(range(n)) or max(map(len, later.values()), default=0) != degeneracy:
        raise SystemExit(f"Invalid peeling order: {n=}, {edges=}, {order=}, {degeneracy=}")

    # Increasing k weakens both bounds and relaxes the red degree constraint.
    for d, optimum in enumerate(alpha):
        k = max(degeneracy, d + 1)
        red_limit = k - d - 1
        if (k + d + 1) * optimum < (d + 1) * n or optimum + alpha[red_limit] < n:
            raise SystemExit(f"Bound failed: {n=}, {edges=}, {k=}, {d=}, {alpha=}")

        selected, incoming = greedy(neighbors, order, d)
        outgoing = sum(len(later[v] - selected) for v in selected)
        size = len(selected)
        counts_ok = (d + 1) * (n - size) <= incoming == outgoing <= k * size
        bound_ok = (d + 1) * n <= (k + d + 1) * size
        if degrees[selected] > d or not counts_ok or not bound_ok:
            raise SystemExit(
                f"Forward selection failed: {n=}, {edges=}, {order=}, {k=}, {d=}, "
                f"{selected=}, {degrees[selected]=}, {incoming=}, {outgoing=}, {bound_ok=}"
            )

        blue, _ = greedy(neighbors, reversed(order), d)
        red = vertices - blue
        if degrees[blue] > d or degrees[red] > red_limit:
            raise SystemExit(
                f"Reverse partition failed: {n=}, {edges=}, {order=}, {k=}, {d=}, "
                f"{blue=}, {red=}, {degrees[blue]=}, {degrees[red]=}, {red_limit=}"
            )
    return len(alpha)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--max-n", type=int, choices=range(7), default=5,
        help="largest number of vertices to enumerate (default 5)",
    )
    args = parser.parse_args()
    graphs = trials = 0
    for n in range(args.max_n + 1):
        pairs = list(combinations(range(n), 2))
        for edges in subsets(pairs):
            trials += check_graph(n, edges)
            graphs += 1
    print(f"PASS: n=0..{args.max_n}, {graphs} labeled graphs, {trials} parameter trials")


if __name__ == "__main__":
    main()
