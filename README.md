# On the Parity Bias of Missing Integers in Overpartition $k$-Tuples (`arXiv:2612.30858`)

A complete, self-contained, pure-Mathlib Lean 4 (`v4.35.0`) formalization of:

> Gitartha Kalita and Manjil P. Saikia,
> *On the Parity Bias of Missing Integers in Overpartition $k$-Tuples*,
> [`arXiv:2612.30858`](https://arxiv.org/abs/2612.30858) (December 2026).

## Main Results

All eight main theorems of `arXiv:2612.30858` are stated directly from the combinatorial definition of $\mathcal{M}_k(N)$ (over Mathlib's `Nat.Partition`, `Finset`, `padicValNat`, and `Int.ModEq`) in [`Challenge.lean`](Challenge.lean) and proved without `sorry` in [`OverpartitionParityBias/`](OverpartitionParityBias/) and [`Solution.lean`](Solution.lean):

1. **`OverpartitionParityBias.thm_main1`** (*Theorem 1.1*): $\mathcal{M}_k(N) \equiv 0 \pmod{2^{\alpha+1}}$, $\mathcal{M}_k(8n+5) \equiv 0 \pmod{2^{\alpha+2}}$, $\mathcal{M}_k(4n+3) \equiv 0 \pmod{2^{\alpha+3}}$, and $\mathcal{M}_k(8n+6) \equiv 0 \pmod{2^{\alpha+3}}$.
2. **`OverpartitionParityBias.thm_main2`** (*Theorem 1.2*): For $N \equiv 2 \pmod 4$, $\mathcal{M}_k(N) \equiv 2k(k-1)r_2(N) \pmod{2^{\alpha+3}}$, $\mathcal{M}_k(N) \equiv 2^{\alpha+1}\delta(N) \pmod{2^{\alpha+2}}$ when $\alpha \ge 1$, and $\mathcal{M}_k(16n+10) \equiv 0 \pmod{2^{\alpha+2}}$.
3. **`OverpartitionParityBias.thm_main3`** (*Theorem 1.3*): $\mathcal{M}_k(16n+14) \equiv 0 \pmod{2^{\alpha+4}}$ for $\alpha \ge 1$, and $\mathcal{M}_k(8n+3) \equiv 0 \pmod{2^{\alpha+4}}$ for $\alpha \ge 2$.
4. **`OverpartitionParityBias.thm_c1`** (*Theorem 1.4*): $\mathcal{M}_k(4^j(4n+3)) \equiv 0 \pmod{2^{\alpha+3}}$ for $j \ge 1$.
5. **`OverpartitionParityBias.thm_c2`** (*Theorem 1.5*): $\mathcal{M}_k(4^j(8n+3)) \equiv 0 \pmod{2^{\alpha+4}}$ for $\alpha \ge 2, j \ge 1$.
6. **`OverpartitionParityBias.thm_c3`** (*Theorem 1.6*): $\mathcal{M}_k(4^j(8n+6)) \equiv 0 \pmod{2^{\alpha+3}}$ and (for $\alpha \ge 1$) $\mathcal{M}_k(4^j(16n+14)) \equiv 0 \pmod{2^{\alpha+4}}$ for $j \ge 1$.
7. **`OverpartitionParityBias.thm_square`** (*Theorem 1.7*): $\mathcal{M}_k(N) \equiv 2^{\alpha+1} \pmod{2^{\alpha+2}}$ if and only if $N$ is a square, or $k$ is even and $N$ is twice a square.
8. **`OverpartitionParityBias.thm_orbits`** (*Theorem 1.8*): Both $\mathcal{M}_k(N) \equiv 2k(\varepsilon_k(N) r_1(N) + (k-1) r_2(N)) \pmod{2^{\alpha+3}}$ and $\mathcal{M}_k(N) \equiv k\mathcal{M}_1(N) + 4(-1)^N\binom{k}{2} r_2(N) + 8\binom{k}{3} r_3(N) + 16\binom{k}{4} r_4(N) \pmod{2^{\alpha+4}}$.

All prerequisites (combinatorial generating function $\sum \mathcal{M}_1(n) q^n = (-3q;q)_\infty/(-q;q)_\infty$, Gauss's theta identity $\varphi(-q) = f_1^2/f_2$, Sarmah–Kalita's single-colour lemma, and Dirichlet's formula for $x^2 + 2y^2 = N$ via unique factorization in $\mathbb{Z}[\sqrt{-2}]$) are proved from first principles in pure Mathlib.

## Verification & Palomar Compliance

- **Toolchain**: `leanprover/lean4:v4.35.0` (Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`)
- **Module system**: Every `.lean` source file starts with `module` (≤ 10,000 lines)
- **Strict compiler flags**: `-DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`
- **Axioms (`Audit.lean`)**: Strictly `[propext, Classical.choice, Quot.sound]`
- **Comparator**: Configured via [`comparator.json`](comparator.json) (`Challenge` vs `Solution`, `definition_names: []`, `enable_nanoda: true`)

## License

Apache License 2.0 (see [`LICENSE`](LICENSE)).
