# Large degenerate induced subgraphs in sparse graphs

Lean formalization by **Sehoon Kim** with OpenAI Codex. See [authorship and automation](formalization.yaml).

This project formalizes **Theorem 1** of Alexander Clow, Sean Kim and Ladislav Stacho,
[*A Note on Large Degenerate Induced Subgraphs in Sparse Graphs*](https://doi.org/10.37236/14959),
*Electronic Journal of Combinatorics* 33(2), P2.41 (2026).
The [preprint](https://arxiv.org/abs/2511.13693v2) numbers it Theorem 1.1.

## Earlier formalization

Google DeepMind's [formal-papers-2025 project](https://github.com/google-deepmind/formal-papers-2025/blob/e6720d19c303b72fdea348bdc7aa3445a0a095cf/arxiv/2511.13693/Papers/arxiv_2511_13693/DegenerateSubgraphs.lean#L436-L477)
already contains a Lean proof of both bounds and the partition in
`thm_main_degen`. We found that proof after submitting our initial snapshot.
We developed this implementation independently from the paper. It expresses
both bounds over natural numbers and proves the partition by induction on
finite vertex sets. We make no claim of priority.

## Statement

A finite simple graph is $d$-degenerate if each nonempty vertex subset has a
vertex with at most $d$ neighbors inside that subset. This also covers arbitrary
subgraphs, since deleting edges can only decrease degrees. Let $\alpha_d(G)$ be
the largest size of a vertex set inducing a $d$-degenerate subgraph of $G$.

For natural numbers $d<k$ and a $k$-degenerate graph $G$ on $n$ vertices,

$$
\alpha_d(G)\ \ge\ \max\left\{\frac{(d+1)n}{k+d+1},\ n-\alpha_{k-d-1}(G)\right\}.
$$

Moreover, the vertices admit a disjoint partition $X\cup Y=V(G)$ such that
$G[X]$ is $d$-degenerate and $G[Y]$ is $(k-d-1)$-degenerate. Empty parts are allowed.

The result links two familiar problems in extremal graph theory. At $d=0$,
the selected vertices form an independent set. At $d=1$, they induce a forest.
For instance, every 2-degenerate graph has an induced forest on at least half
its vertices. The complementary term can strengthen the size guarantee.
For $K_4$ with $k=3$ and $d=1$, the numerical bounds are $8/5$ and $2$.
Taking five disjoint copies gives bounds of $8$ and $10$, and the largest
induced forest has exactly $10$ vertices.

## Two ways to use a degeneracy order

Remove a vertex of degree at most $k$ from the remaining graph, repeatedly.
The Lean proof implements this by induction on finite vertex sets.

1. **In removal order**, keep a vertex if it has at most $d$ previously kept
   neighbors. Count the edges between kept and unprocessed vertices.
   Keeping a vertex creates at most $k$ such edges. Rejecting one removes
   at least $d+1$. The count begins and ends at zero, so the final set $B$
   satisfies $(d+1)(n-|B|)\le k|B|$.
2. **In reverse order**, put each vertex into $X$ if it has at most $d$
   neighbors there. Otherwise, at least $d+1$ of its at most $k$ already
   placed neighbors belong to $X$, so at most $k-d-1$ belong to $Y$.
   Assign it to $Y$. Each insertion preserves the required degeneracy.
   The partition gives $n=|X|+|Y|\le\alpha_d(G)+\alpha_{k-d-1}(G)$.

The two constructions can select different sets. On the path $1,0,3,2$ with
$d=0$ and removal order $1,0,2,3$, the forward rule keeps vertices 1 and 2.
The remaining vertices are adjacent. The reverse rule puts 1 and 3 in one
independent set and 0 and 2 in the other.

## Lean correspondence

- [Challenge.lean](Challenge.lean) contains the definitions and the single
  theorem statement. Its deliberate `sorry` is the comparison target.
- [InducedDegeneracy.lean](InducedDegeneracy.lean) proves the size and partition
  lemmas for arbitrary finite vertex sets.
- [Solution.lean](Solution.lean) proves that the maximum is attained and
  dominates every eligible set. `InducedDegeneracy.clow_kim_stacho`
  combines both inequalities and the partition in one conjunction. It clears
  the positive denominator and uses addition to avoid truncated subtraction.
  Decidable equality and adjacency can always be supplied classically.
- [formalization.yaml](formalization.yaml) describes provenance and review.
  The repository owner directed the formalization. Codex agents wrote the Lean
  proof and tests, and checked the statement against the paper. Independent
  human review is pending. The later results on surfaces are outside the scope.

## Reproduce the checks

Install Git, [elan](https://github.com/leanprover/elan), Python 3.9 or later
and Ruby. Lean and Mathlib are pinned to v4.37.1.

```bash
lake exe cache get Challenge Solution
bash scripts/check.sh
lake env leanchecker --fresh Solution
```

The check script compares the compiled statement and both definitions, checks
axiom dependencies and runs [the finite experiment](scripts/experiment.py).
For each of the 33,868 labeled graphs on zero through six vertices, the experiment
computes the exact maxima over all subsets independently of the two greedy
constructions. For each tested $d$ it uses the smallest admissible $k$,
which makes both bounds strongest. There are 202,014 trials.

On Linux with bubblewrap installed, run `bash scripts/verify-comparator.sh`.
The [Palomar submission guide](https://palomar-registry.org/how-to-submit)
describes the [submission process](https://submit.palomar-registry.org/).

## 한국어 안내

정리 1의 두 하한과 정점 분할을 모두 증명했습니다. 순방향으로 정점을 고르면
크기 하한을 얻고, 역순으로 배치하면 두 집합의 퇴화도 조건을 동시에 만족합니다.
두 방법에서 선택한 집합은 서로 다를 수 있습니다.

레포 루트에서 `bash scripts/check.sh`를 실행하면 전수검사와 Lean 검증을
반복할 수 있습니다. 실행별 로그는 `.cache/checks/`에 저장합니다.
증명만 다시 빌드하려면 `lake build Solution`을 사용하세요.
