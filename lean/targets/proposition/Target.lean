import Mathlib

def wishpool_target_prop : Prop :=
  let pauliEntry : Fin 4 → Fin 2 → Fin 2 → ℂ := fun a r c =>
    if a = 0 then
      if r = c then 1 else 0
    else if a = 1 then
      if r = c then 0 else 1
    else if a = 2 then
      if r = c then 0 else if r = 0 then -Complex.I else Complex.I
    else
      if r ≠ c then 0 else if r = 0 then 1 else -1
  let sectorLength (ψ : (Fin 5 → Fin 2) → ℂ) (m : ℕ) : ℝ :=
    Finset.sum
      (Finset.univ.filter fun word : Fin 5 → Fin 4 =>
        (Finset.univ.filter fun i : Fin 5 => word i ≠ 0).card = m)
      (fun word =>
        ‖Finset.sum Finset.univ (fun x : Fin 5 → Fin 2 =>
          Finset.sum Finset.univ (fun y : Fin 5 → Fin 2 =>
            star (ψ x) *
              Finset.prod Finset.univ (fun i : Fin 5 => pauliEntry (word i) (x i) (y i)) *
              ψ y))‖ ^ 2)
  ∀ s : Fin 5 → ℝ,
    (∃ ψ : (Fin 5 → Fin 2) → ℂ,
      Finset.sum Finset.univ (fun x => ‖ψ x‖ ^ 2) = 1 ∧
        ∀ m : Fin 5, s m = sectorLength ψ (m.val + 1)) ↔
      0 ≤ s 0 ∧ s 0 ≤ 5 ∧ 2 * s 0 ≤ s 1 ∧ s 1 ≤ 10 ∧
        s 2 = 10 + 2 * s 0 - s 1 ∧
        s 3 = 15 - s 1 ∧
        s 4 = 6 - 3 * s 0 + s 1
