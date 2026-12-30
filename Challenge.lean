module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import Mathlib.Data.Int.ModEq

public section

/-!
# Advertised statements: Parity Bias of Missing Integers in Overpartition `k`-Tuples

Pure-Mathlib statement surface for all eight main theorems of:
Gitartha Kalita and Manjil P. Saikia,
*On the Parity Bias of Missing Integers in Overpartition $k$-Tuples*,
`arXiv:2612.30858` (December 2026).

For an overpartition `(π, ov)` (an ordinary partition `π : Nat.Partition m` together with a
subset `ov ⊆ π.parts.toFinset` of distinct parts whose first occurrence is overlined), the
number of missing integers is the number of positive integers strictly less than the largest
part of `π` that do not appear in `π`. For `k ≥ 1`, `M k N` is the sum of
`(-1)^(s(π_1) + ⋯ + s(π_k))` over all ordered `k`-tuples of overpartitions of total size `N`,
and `r m N` counts ordered `m`-tuples `(a_1, ..., a_m) ∈ ℤ_{≥1}^m` with `a_1^2 + ⋯ + a_m^2 = N`.
-/

/-- **Theorem 1.1 (`arXiv:2612.30858`)**: Infinite families of 2-adic congruences for `M_k(N)`
modulo `2^(α+1)`, `2^(α+2)`, and `2^(α+3)`, where `α = ν_2(k)`. -/
theorem OverpartitionParityBias.thm_main1
    (k : ℕ) (hk : 1 ≤ k) :
    let α := padicValNat 2 k
    let M : ℕ → ℕ → ℤ := fun j N =>
      ∑ c ∈ (Fintype.piFinset fun _ : Fin j => Finset.range (N + 1)).filter (fun c => ∑ i, c i = N),
        ∏ i : Fin j, ∑ π : Nat.Partition (c i), ∑ _ov ∈ π.parts.toFinset.powerset,
          ((-1 : ℤ) ^ ((Finset.Ioo 0 (π.parts.toFinset.sup id)).filter (· ∉ π.parts)).card)
    (∀ N : ℕ, 1 ≤ N → M k N ≡ 0 [ZMOD (2 ^ (α + 1) : ℤ)]) ∧
    (∀ n : ℕ, M k (8 * n + 5) ≡ 0 [ZMOD (2 ^ (α + 2) : ℤ)]) ∧
    (∀ n : ℕ, M k (4 * n + 3) ≡ 0 [ZMOD (2 ^ (α + 3) : ℤ)]) ∧
    (∀ n : ℕ, M k (8 * n + 6) ≡ 0 [ZMOD (2 ^ (α + 3) : ℤ)]) := by
  sorry

/-- **Theorem 1.2 (`arXiv:2612.30858`)**: Congruence for `N ≡ 2 (mod 4)` in terms of `r_2(N)`,
its `δ(N)` consequence for even `k`, and the family `M_k(16n+10) ≡ 0 (mod 2^(α+2))`. -/
theorem OverpartitionParityBias.thm_main2
    (k : ℕ) (hk : 1 ≤ k) :
    let α := padicValNat 2 k
    let M : ℕ → ℕ → ℤ := fun j N =>
      ∑ c ∈ (Fintype.piFinset fun _ : Fin j => Finset.range (N + 1)).filter (fun c => ∑ i, c i = N),
        ∏ i : Fin j, ∑ π : Nat.Partition (c i), ∑ _ov ∈ π.parts.toFinset.powerset,
          ((-1 : ℤ) ^ ((Finset.Ioo 0 (π.parts.toFinset.sup id)).filter (· ∉ π.parts)).card)
    let r : ℕ → ℕ → ℕ := fun m N =>
      ((Fintype.piFinset fun _ : Fin m => Finset.Icc 1 N).filter (fun a => ∑ i, a i ^ 2 = N)).card
    (∀ N : ℕ, N % 4 = 2 →
      M k N ≡ 2 * (k : ℤ) * ((k : ℤ) - 1) * (r 2 N : ℤ) [ZMOD (2 ^ (α + 3) : ℤ)]) ∧
    (1 ≤ α → ∀ N : ℕ, N % 4 = 2 →
      ((∃ a : ℕ, Odd a ∧ N = 2 * a ^ 2) → M k N ≡ (2 ^ (α + 1) : ℤ) [ZMOD (2 ^ (α + 2) : ℤ)]) ∧
      ((¬ ∃ a : ℕ, Odd a ∧ N = 2 * a ^ 2) → M k N ≡ 0 [ZMOD (2 ^ (α + 2) : ℤ)])) ∧
    (∀ n : ℕ, M k (16 * n + 10) ≡ 0 [ZMOD (2 ^ (α + 2) : ℤ)]) := by
  sorry

/-- **Theorem 1.3 (`arXiv:2612.30858`)**: Higher-modulus congruences modulo `2^(α+4)` for
`16n + 14` (when `α ≥ 1`) and `8n + 3` (when `α ≥ 2`). -/
theorem OverpartitionParityBias.thm_main3
    (k : ℕ) (hk : 1 ≤ k) :
    let α := padicValNat 2 k
    let M : ℕ → ℕ → ℤ := fun j N =>
      ∑ c ∈ (Fintype.piFinset fun _ : Fin j => Finset.range (N + 1)).filter (fun c => ∑ i, c i = N),
        ∏ i : Fin j, ∑ π : Nat.Partition (c i), ∑ _ov ∈ π.parts.toFinset.powerset,
          ((-1 : ℤ) ^ ((Finset.Ioo 0 (π.parts.toFinset.sup id)).filter (· ∉ π.parts)).card)
    (1 ≤ α → ∀ n : ℕ, M k (16 * n + 14) ≡ 0 [ZMOD (2 ^ (α + 4) : ℤ)]) ∧
    (2 ≤ α → ∀ n : ℕ, M k (8 * n + 3) ≡ 0 [ZMOD (2 ^ (α + 4) : ℤ)]) := by
  sorry

/-- **Theorem 1.4 (`arXiv:2612.30858`)**: `4^j`-scaled congruence `M_k(4^j (4n + 3)) ≡ 0 (mod 2^(α+3))`. -/
theorem OverpartitionParityBias.thm_c1
    (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : 1 ≤ j) (n : ℕ) :
    let α := padicValNat 2 k
    let M : ℕ → ℕ → ℤ := fun l N =>
      ∑ c ∈ (Fintype.piFinset fun _ : Fin l => Finset.range (N + 1)).filter (fun c => ∑ i, c i = N),
        ∏ i : Fin l, ∑ π : Nat.Partition (c i), ∑ _ov ∈ π.parts.toFinset.powerset,
          ((-1 : ℤ) ^ ((Finset.Ioo 0 (π.parts.toFinset.sup id)).filter (· ∉ π.parts)).card)
    M k (4 ^ j * (4 * n + 3)) ≡ 0 [ZMOD (2 ^ (α + 3) : ℤ)] := by
  sorry

/-- **Theorem 1.5 (`arXiv:2612.30858`)**: `4^j`-scaled congruence `M_k(4^j (8n + 3)) ≡ 0 (mod 2^(α+4))`
for `α ≥ 2`. -/
theorem OverpartitionParityBias.thm_c2
    (k : ℕ) (hk : 1 ≤ k) (hα : 2 ≤ padicValNat 2 k) (j : ℕ) (hj : 1 ≤ j) (n : ℕ) :
    let α := padicValNat 2 k
    let M : ℕ → ℕ → ℤ := fun l N =>
      ∑ c ∈ (Fintype.piFinset fun _ : Fin l => Finset.range (N + 1)).filter (fun c => ∑ i, c i = N),
        ∏ i : Fin l, ∑ π : Nat.Partition (c i), ∑ _ov ∈ π.parts.toFinset.powerset,
          ((-1 : ℤ) ^ ((Finset.Ioo 0 (π.parts.toFinset.sup id)).filter (· ∉ π.parts)).card)
    M k (4 ^ j * (8 * n + 3)) ≡ 0 [ZMOD (2 ^ (α + 4) : ℤ)] := by
  sorry

/-- **Theorem 1.6 (`arXiv:2612.30858`)**: `4^j`-scaled congruences for `8n + 6` modulo `2^(α+3)`
and (for `α ≥ 1`) for `16n + 14` modulo `2^(α+4)`. -/
theorem OverpartitionParityBias.thm_c3
    (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : 1 ≤ j) (n : ℕ) :
    let α := padicValNat 2 k
    let M : ℕ → ℕ → ℤ := fun l N =>
      ∑ c ∈ (Fintype.piFinset fun _ : Fin l => Finset.range (N + 1)).filter (fun c => ∑ i, c i = N),
        ∏ i : Fin l, ∑ π : Nat.Partition (c i), ∑ _ov ∈ π.parts.toFinset.powerset,
          ((-1 : ℤ) ^ ((Finset.Ioo 0 (π.parts.toFinset.sup id)).filter (· ∉ π.parts)).card)
    M k (4 ^ j * (8 * n + 6)) ≡ 0 [ZMOD (2 ^ (α + 3) : ℤ)] ∧
    (1 ≤ α → M k (4 ^ j * (16 * n + 14)) ≡ 0 [ZMOD (2 ^ (α + 4) : ℤ)]) := by
  sorry

/-- **Theorem 1.7 (`arXiv:2612.30858`)**: Exact characterization of when `2^(α+1)` is the exact
power of `2` dividing `M_k(N)`: iff `N` is a square, or `k` is even and `N` is twice a square. -/
theorem OverpartitionParityBias.thm_square
    (k : ℕ) (hk : 1 ≤ k) (N : ℕ) (hN : 1 ≤ N) :
    let α := padicValNat 2 k
    let M : ℕ → ℕ → ℤ := fun l m =>
      ∑ c ∈ (Fintype.piFinset fun _ : Fin l => Finset.range (m + 1)).filter (fun c => ∑ i, c i = m),
        ∏ i : Fin l, ∑ π : Nat.Partition (c i), ∑ _ov ∈ π.parts.toFinset.powerset,
          ((-1 : ℤ) ^ ((Finset.Ioo 0 (π.parts.toFinset.sup id)).filter (· ∉ π.parts)).card)
    M k N ≡ (2 ^ (α + 1) : ℤ) [ZMOD (2 ^ (α + 2) : ℤ)] ↔
      (∃ a : ℕ, N = a ^ 2) ∨ (Even k ∧ ∃ a : ℕ, N = 2 * a ^ 2) := by
  sorry

/-- **Theorem 1.8 (`arXiv:2612.30858`)**: Orbit congruences for `M_k(N)` modulo `2^(α+3)`
(in terms of `r_1, r_2`) and modulo `2^(α+4)` (reducing to `M_1(N)` and `r_2, r_3, r_4`). -/
theorem OverpartitionParityBias.thm_orbits
    (k : ℕ) (hk : 1 ≤ k) (N : ℕ) (hN : 1 ≤ N) :
    let α := padicValNat 2 k
    let M : ℕ → ℕ → ℤ := fun l m =>
      ∑ c ∈ (Fintype.piFinset fun _ : Fin l => Finset.range (m + 1)).filter (fun c => ∑ i, c i = m),
        ∏ i : Fin l, ∑ π : Nat.Partition (c i), ∑ _ov ∈ π.parts.toFinset.powerset,
          ((-1 : ℤ) ^ ((Finset.Ioo 0 (π.parts.toFinset.sup id)).filter (· ∉ π.parts)).card)
    let r : ℕ → ℕ → ℕ := fun m n =>
      ((Fintype.piFinset fun _ : Fin m => Finset.Icc 1 n).filter (fun a => ∑ i, a i ^ 2 = n)).card
    let ε : ℤ := if Even N ∧ ¬ (4 ∣ k) then -1 else 1
    M k N ≡ 2 * (k : ℤ) * (ε * (r 1 N : ℤ) + ((k : ℤ) - 1) * (r 2 N : ℤ))
        [ZMOD (2 ^ (α + 3) : ℤ)] ∧
    M k N ≡ (k : ℤ) * M 1 N +
        4 * (-1 : ℤ) ^ N * (Nat.choose k 2 : ℤ) * (r 2 N : ℤ) +
        8 * (Nat.choose k 3 : ℤ) * (r 3 N : ℤ) +
        16 * (Nat.choose k 4 : ℤ) * (r 4 N : ℤ)
        [ZMOD (2 ^ (α + 4) : ℤ)] := by
  sorry
