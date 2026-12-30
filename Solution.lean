module

public import OverpartitionParityBias

public section

/-!
# Proved solutions for `Challenge.lean` (`arXiv:2612.30858`)

Re-exports the exact eight theorems declared in `Challenge.lean` with full proofs from
`OverpartitionParityBias.Main` using only standard axioms `[propext, Quot.sound, Classical.choice]`.
-/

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
    (∀ n : ℕ, M k (8 * n + 6) ≡ 0 [ZMOD (2 ^ (α + 3) : ℤ)]) :=
  OverpartitionParityBias.thm_main1_proof k hk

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
    (∀ n : ℕ, M k (16 * n + 10) ≡ 0 [ZMOD (2 ^ (α + 2) : ℤ)]) :=
  OverpartitionParityBias.thm_main2_proof k hk

theorem OverpartitionParityBias.thm_main3
    (k : ℕ) (hk : 1 ≤ k) :
    let α := padicValNat 2 k
    let M : ℕ → ℕ → ℤ := fun j N =>
      ∑ c ∈ (Fintype.piFinset fun _ : Fin j => Finset.range (N + 1)).filter (fun c => ∑ i, c i = N),
        ∏ i : Fin j, ∑ π : Nat.Partition (c i), ∑ _ov ∈ π.parts.toFinset.powerset,
          ((-1 : ℤ) ^ ((Finset.Ioo 0 (π.parts.toFinset.sup id)).filter (· ∉ π.parts)).card)
    (1 ≤ α → ∀ n : ℕ, M k (16 * n + 14) ≡ 0 [ZMOD (2 ^ (α + 4) : ℤ)]) ∧
    (2 ≤ α → ∀ n : ℕ, M k (8 * n + 3) ≡ 0 [ZMOD (2 ^ (α + 4) : ℤ)]) :=
  OverpartitionParityBias.thm_main3_proof k hk

theorem OverpartitionParityBias.thm_c1
    (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : 1 ≤ j) (n : ℕ) :
    let α := padicValNat 2 k
    let M : ℕ → ℕ → ℤ := fun l N =>
      ∑ c ∈ (Fintype.piFinset fun _ : Fin l => Finset.range (N + 1)).filter (fun c => ∑ i, c i = N),
        ∏ i : Fin l, ∑ π : Nat.Partition (c i), ∑ _ov ∈ π.parts.toFinset.powerset,
          ((-1 : ℤ) ^ ((Finset.Ioo 0 (π.parts.toFinset.sup id)).filter (· ∉ π.parts)).card)
    M k (4 ^ j * (4 * n + 3)) ≡ 0 [ZMOD (2 ^ (α + 3) : ℤ)] :=
  OverpartitionParityBias.thm_c1_proof k hk j hj n

theorem OverpartitionParityBias.thm_c2
    (k : ℕ) (hk : 1 ≤ k) (hα : 2 ≤ padicValNat 2 k) (j : ℕ) (hj : 1 ≤ j) (n : ℕ) :
    let α := padicValNat 2 k
    let M : ℕ → ℕ → ℤ := fun l N =>
      ∑ c ∈ (Fintype.piFinset fun _ : Fin l => Finset.range (N + 1)).filter (fun c => ∑ i, c i = N),
        ∏ i : Fin l, ∑ π : Nat.Partition (c i), ∑ _ov ∈ π.parts.toFinset.powerset,
          ((-1 : ℤ) ^ ((Finset.Ioo 0 (π.parts.toFinset.sup id)).filter (· ∉ π.parts)).card)
    M k (4 ^ j * (8 * n + 3)) ≡ 0 [ZMOD (2 ^ (α + 4) : ℤ)] :=
  OverpartitionParityBias.thm_c2_proof k hk hα j hj n

theorem OverpartitionParityBias.thm_c3
    (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : 1 ≤ j) (n : ℕ) :
    let α := padicValNat 2 k
    let M : ℕ → ℕ → ℤ := fun l N =>
      ∑ c ∈ (Fintype.piFinset fun _ : Fin l => Finset.range (N + 1)).filter (fun c => ∑ i, c i = N),
        ∏ i : Fin l, ∑ π : Nat.Partition (c i), ∑ _ov ∈ π.parts.toFinset.powerset,
          ((-1 : ℤ) ^ ((Finset.Ioo 0 (π.parts.toFinset.sup id)).filter (· ∉ π.parts)).card)
    M k (4 ^ j * (8 * n + 6)) ≡ 0 [ZMOD (2 ^ (α + 3) : ℤ)] ∧
    (1 ≤ α → M k (4 ^ j * (16 * n + 14)) ≡ 0 [ZMOD (2 ^ (α + 4) : ℤ)]) :=
  OverpartitionParityBias.thm_c3_proof k hk j hj n

theorem OverpartitionParityBias.thm_square
    (k : ℕ) (hk : 1 ≤ k) (N : ℕ) (hN : 1 ≤ N) :
    let α := padicValNat 2 k
    let M : ℕ → ℕ → ℤ := fun l m =>
      ∑ c ∈ (Fintype.piFinset fun _ : Fin l => Finset.range (m + 1)).filter (fun c => ∑ i, c i = m),
        ∏ i : Fin l, ∑ π : Nat.Partition (c i), ∑ _ov ∈ π.parts.toFinset.powerset,
          ((-1 : ℤ) ^ ((Finset.Ioo 0 (π.parts.toFinset.sup id)).filter (· ∉ π.parts)).card)
    M k N ≡ (2 ^ (α + 1) : ℤ) [ZMOD (2 ^ (α + 2) : ℤ)] ↔
      (∃ a : ℕ, N = a ^ 2) ∨ (Even k ∧ ∃ a : ℕ, N = 2 * a ^ 2) :=
  OverpartitionParityBias.thm_square_proof k hk N hN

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
  have h := OverpartitionParityBias.thm_orbits_proof k hk N hN
  rw [← OverpartitionParityBias.Mk_one N] at h
  exact h
