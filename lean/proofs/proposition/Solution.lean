import Mathlib
import Target

private def pauliEntry : Fin 4 → Fin 2 → Fin 2 → ℂ := fun a r c =>
  if a = 0 then
    if r = c then 1 else 0
  else if a = 1 then
    if r = c then 0 else 1
  else if a = 2 then
    if r = c then 0 else if r = 0 then -Complex.I else Complex.I
  else
    if r ≠ c then 0 else if r = 0 then 1 else -1

private def expVal {n : ℕ} (ψ : (Fin n → Fin 2) → ℂ) (w : Fin n → Fin 4) : ℂ :=
  Finset.sum Finset.univ (fun x : Fin n → Fin 2 =>
    Finset.sum Finset.univ (fun y : Fin n → Fin 2 =>
      star (ψ x) * Finset.prod Finset.univ (fun i : Fin n => pauliEntry (w i) (x i) (y i)) * ψ y))

private noncomputable def sectorLengthN {n : ℕ} (ψ : (Fin n → Fin 2) → ℂ) (m : ℕ) : ℝ :=
  Finset.sum
    (Finset.univ.filter fun word : Fin n → Fin 4 =>
      (Finset.univ.filter fun i : Fin n => word i ≠ 0).card = m)
    (fun word => ‖expVal ψ word‖ ^ 2)

private lemma pauliEntry_herm (a : Fin 4) (r c : Fin 2) :
    star (pauliEntry a r c) = pauliEntry a c r := by
  fin_cases a <;> fin_cases r <;> fin_cases c <;> simp [pauliEntry]

private lemma expVal_star {n : ℕ} (ψ : (Fin n → Fin 2) → ℂ) (w : Fin n → Fin 4) :
    star (expVal ψ w) = expVal ψ w := by
  unfold expVal
  rw [star_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [star_mul, star_star, star_prod, pauliEntry_herm]
  ring

private lemma norm_sq_complex_eq_star_mul (z : ℂ) :
    ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm, Complex.mul_conj]

private lemma norm_sq_expVal_eq {n : ℕ} (ψ : (Fin n → Fin 2) → ℂ) (w : Fin n → Fin 4) :
    ((‖expVal ψ w‖ ^ 2 : ℝ) : ℂ) = expVal ψ w * expVal ψ w := by
  rw [norm_sq_complex_eq_star_mul, expVal_star]

private lemma pauli_weight_sum (α β : ℂ) (x₁ x₂ y₁ y₂ : Fin 2) :
    Finset.sum Finset.univ (fun a : Fin 4 =>
      (if a = 0 then α else β) * pauliEntry a x₁ y₁ * pauliEntry a x₂ y₂) =
    (α - β) * (if x₁ = y₁ ∧ x₂ = y₂ then 1 else 0) +
      2 * β * (if x₁ = y₂ ∧ x₂ = y₁ then 1 else 0) := by
  fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;>
    simp [Fin.sum_univ_four, pauliEntry] <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

private def swapOn {n : ℕ} (S : Finset (Fin n)) (x₁ x₂ : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun i => if i ∈ S then x₂ i else x₁ i

private lemma swapOn_swapOn {n : ℕ} (S T : Finset (Fin n)) (x₁ x₂ : Fin n → Fin 2) :
    swapOn S (swapOn T x₁ x₂) (swapOn T x₂ x₁) = swapOn (symmDiff S T) x₁ x₂ := by
  ext i
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
    simp [swapOn, hS, hT, symmDiff, Finset.mem_sdiff]

private lemma swapOn_compl {n : ℕ} (S : Finset (Fin n)) (x₁ x₂ : Fin n → Fin 2) :
    swapOn Sᶜ x₁ x₂ = swapOn S x₂ x₁ := by
  ext i
  by_cases hS : i ∈ S <;> simp [swapOn, hS]

private lemma swapOn_invol {n : ℕ} (S : Finset (Fin n)) :
    Function.Involutive (fun p : (Fin n → Fin 2) × (Fin n → Fin 2) =>
      (swapOn S p.1 p.2, swapOn S p.2 p.1)) := by
  intro ⟨x₁, x₂⟩
  ext i <;> by_cases hS : i ∈ S <;> simp [swapOn, hS]

private def projT {n : ℕ} (T : Finset (Fin n)) (ψ : (Fin n → Fin 2) → ℂ)
    (x₁ x₂ : Fin n → Fin 2) : ℂ :=
  Finset.sum Finset.univ (fun S : Finset (Fin n) =>
    ((-1 : ℂ) ^ (S ∩ T).card) * ψ (swapOn S x₁ x₂) * ψ (swapOn S x₂ x₁))

private lemma neg_one_pow_symmDiff_inter {n : ℕ} (S₁ S₂ T : Finset (Fin n)) :
    ((-1 : ℂ) ^ (S₁ ∩ T).card) * ((-1 : ℂ) ^ (S₂ ∩ T).card) =
    ((-1 : ℂ) ^ ((symmDiff S₁ S₂) ∩ T).card) := by
  have hcard : (S₁ ∩ T).card + (S₂ ∩ T).card =
      ((symmDiff S₁ S₂) ∩ T).card + 2 * (S₁ ∩ S₂ ∩ T).card := by
    have h1 : (S₁ ∩ T).card = ((S₁ \ S₂) ∩ T).card + (S₁ ∩ S₂ ∩ T).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext i; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
      · rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [Finset.mem_inter, Finset.mem_sdiff] at hi1 hi2; exact hi1.1.2 hi2.1.2
    have h2 : (S₂ ∩ T).card = ((S₂ \ S₁) ∩ T).card + (S₁ ∩ S₂ ∩ T).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext i; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]; tauto
      · rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [Finset.mem_inter, Finset.mem_sdiff] at hi1 hi2; exact hi1.1.2 hi2.1.1
    have h3 : ((symmDiff S₁ S₂) ∩ T).card = ((S₁ \ S₂) ∩ T).card + ((S₂ \ S₁) ∩ T).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext i
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, symmDiff,
          Finset.sup_eq_union]
        tauto
      · rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [Finset.mem_inter, Finset.mem_sdiff] at hi1 hi2; exact hi1.1.2 hi2.1.1
    omega
  rw [← pow_add, hcard, pow_add, pow_mul]
  norm_num

private lemma projT_odd_eq_zero {n : ℕ} (T : Finset (Fin n)) (hodd : Odd T.card)
    (ψ : (Fin n → Fin 2) → ℂ) (x₁ x₂ : Fin n → Fin 2) :
    projT T ψ x₁ x₂ = 0 := by
  have h : projT T ψ x₁ x₂ = -projT T ψ x₁ x₂ := by
    unfold projT
    rw [← Finset.sum_neg_distrib]
    let e : Equiv.Perm (Finset (Fin n)) :=
      ⟨fun S => Sᶜ, fun S => Sᶜ, fun S => compl_compl S, fun S => compl_compl S⟩
    refine Finset.sum_equiv e (by simp) fun S _ => ?_
    change ((-1 : ℂ) ^ (S ∩ T).card) * ψ (swapOn S x₁ x₂) * ψ (swapOn S x₂ x₁) =
      -((-1 : ℂ) ^ (Sᶜ ∩ T).card * ψ (swapOn Sᶜ x₁ x₂) * ψ (swapOn Sᶜ x₂ x₁))
    rw [swapOn_compl, swapOn_compl]
    have hcard : (Sᶜ ∩ T).card + (S ∩ T).card = T.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext i; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl]; tauto
      · rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [Finset.mem_inter, Finset.mem_compl] at hi1 hi2; exact hi1.1 hi2.1
    have hpow : ((-1 : ℂ) ^ (Sᶜ ∩ T).card) = -((-1 : ℂ) ^ (S ∩ T).card) := by
      have hm : ((-1 : ℂ) ^ (Sᶜ ∩ T).card) * ((-1 : ℂ) ^ (S ∩ T).card) = -1 := by
        rw [← pow_add, hcard]
        exact hodd.neg_one_pow
      have hsq : ((-1 : ℂ) ^ (S ∩ T).card) * ((-1 : ℂ) ^ (S ∩ T).card) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc ((-1 : ℂ) ^ (Sᶜ ∩ T).card)
          = ((-1 : ℂ) ^ (Sᶜ ∩ T).card) * (((-1 : ℂ) ^ (S ∩ T).card) * ((-1 : ℂ) ^ (S ∩ T).card)) := by
            rw [hsq, mul_one]
        _ = (((-1 : ℂ) ^ (Sᶜ ∩ T).card) * ((-1 : ℂ) ^ (S ∩ T).card)) * ((-1 : ℂ) ^ (S ∩ T).card) := by
            ring
        _ = -((-1 : ℂ) ^ (S ∩ T).card) := by rw [hm]; ring
    rw [hpow]
    ring
  have h2 : (2 : ℂ) * projT T ψ x₁ x₂ = 0 := by
    calc (2 : ℂ) * projT T ψ x₁ x₂ = projT T ψ x₁ x₂ + projT T ψ x₁ x₂ := by ring
      _ = projT T ψ x₁ x₂ + (-projT T ψ x₁ x₂) := by conv_rhs => rw [← h]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma sum_projT_norm_sq {n : ℕ} (T : Finset (Fin n)) (ψ : (Fin n → Fin 2) → ℂ) :
    ((Finset.sum Finset.univ (fun x₁ : Fin n → Fin 2 =>
      Finset.sum Finset.univ (fun x₂ : Fin n → Fin 2 =>
        ‖projT T ψ x₁ x₂‖ ^ 2)) : ℝ) : ℂ) =
    (2 : ℂ) ^ n * Finset.sum Finset.univ (fun x₁ : Fin n → Fin 2 =>
      Finset.sum Finset.univ (fun x₂ : Fin n → Fin 2 =>
        Finset.sum Finset.univ (fun S : Finset (Fin n) =>
          ((-1 : ℂ) ^ (S ∩ T).card) * star (ψ x₁) * star (ψ x₂) *
            ψ (swapOn S x₁ x₂) * ψ (swapOn S x₂ x₁)))) := by
  simp_rw [Complex.ofReal_sum, norm_sq_complex_eq_star_mul]
  have hexp : ∀ x₁ x₂, star (projT T ψ x₁ x₂) * projT T ψ x₁ x₂ =
      Finset.sum Finset.univ (fun S₁ : Finset (Fin n) =>
        Finset.sum Finset.univ (fun S₂ : Finset (Fin n) =>
          ((-1 : ℂ) ^ (S₁ ∩ T).card) * ((-1 : ℂ) ^ (S₂ ∩ T).card) *
            star (ψ (swapOn S₁ x₁ x₂)) * star (ψ (swapOn S₁ x₂ x₁)) *
            ψ (swapOn S₂ x₁ x₂) * ψ (swapOn S₂ x₂ x₁))) := by
    intro x₁ x₂
    unfold projT
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S₂ _ => ?_
    simp only [star_mul, star_pow, star_neg, star_one]
    ring
  simp_rw [hexp]
  calc Finset.sum Finset.univ (fun x₁ => Finset.sum Finset.univ (fun x₂ =>
        Finset.sum Finset.univ (fun S₁ => Finset.sum Finset.univ (fun S₂ =>
          ((-1 : ℂ) ^ (S₁ ∩ T).card) * ((-1 : ℂ) ^ (S₂ ∩ T).card) *
            star (ψ (swapOn S₁ x₁ x₂)) * star (ψ (swapOn S₁ x₂ x₁)) *
            ψ (swapOn S₂ x₁ x₂) * ψ (swapOn S₂ x₂ x₁)))))
      = Finset.sum Finset.univ (fun S₁ : Finset (Fin n) =>
          Finset.sum Finset.univ (fun p : (Fin n → Fin 2) × (Fin n → Fin 2) =>
            Finset.sum Finset.univ (fun S₂ : Finset (Fin n) =>
              ((-1 : ℂ) ^ (S₁ ∩ T).card) * ((-1 : ℂ) ^ (S₂ ∩ T).card) *
                star (ψ (swapOn S₁ p.1 p.2)) * star (ψ (swapOn S₁ p.2 p.1)) *
                ψ (swapOn S₂ p.1 p.2) * ψ (swapOn S₂ p.2 p.1)))) := by
        rw [← Fintype.sum_prod_type', Finset.sum_comm]
    _ = Finset.sum Finset.univ (fun _S₁ : Finset (Fin n) =>
          Finset.sum Finset.univ (fun p : (Fin n → Fin 2) × (Fin n → Fin 2) =>
            Finset.sum Finset.univ (fun S : Finset (Fin n) =>
              ((-1 : ℂ) ^ (S ∩ T).card) * star (ψ p.1) * star (ψ p.2) *
                ψ (swapOn S p.1 p.2) * ψ (swapOn S p.2 p.1)))) := by
        refine Finset.sum_congr rfl fun S₁ _ => ?_
        refine Finset.sum_equiv (swapOn_invol S₁).toPerm (by simp) fun p _ => ?_
        simp only [Function.Involutive.coe_toPerm]
        let eS : Equiv.Perm (Finset (Fin n)) :=
          ⟨fun S₂ => symmDiff S₂ S₁, fun S₂ => symmDiff S₂ S₁,
           fun S₂ => symmDiff_symmDiff_cancel_right S₁ S₂,
           fun S₂ => symmDiff_symmDiff_cancel_right S₁ S₂⟩
        refine Finset.sum_equiv eS (by simp) fun S₂ _ => ?_
        change ((-1 : ℂ) ^ (S₁ ∩ T).card) * ((-1 : ℂ) ^ (S₂ ∩ T).card) *
            star (ψ (swapOn S₁ p.1 p.2)) * star (ψ (swapOn S₁ p.2 p.1)) *
            ψ (swapOn S₂ p.1 p.2) * ψ (swapOn S₂ p.2 p.1) =
          ((-1 : ℂ) ^ ((symmDiff S₂ S₁) ∩ T).card) *
            star (ψ (swapOn S₁ p.1 p.2)) * star (ψ (swapOn S₁ p.2 p.1)) *
            ψ (swapOn (symmDiff S₂ S₁) (swapOn S₁ p.1 p.2) (swapOn S₁ p.2 p.1)) *
            ψ (swapOn (symmDiff S₂ S₁) (swapOn S₁ p.2 p.1) (swapOn S₁ p.1 p.2))
        rw [swapOn_swapOn, swapOn_swapOn, symmDiff_symmDiff_cancel_right,
          ← neg_one_pow_symmDiff_inter S₂ S₁ T]
        ring
    _ = (2 : ℂ) ^ n * Finset.sum Finset.univ (fun x₁ => Finset.sum Finset.univ (fun x₂ =>
          Finset.sum Finset.univ (fun S : Finset (Fin n) =>
            ((-1 : ℂ) ^ (S ∩ T).card) * star (ψ x₁) * star (ψ x₂) *
              ψ (swapOn S x₁ x₂) * ψ (swapOn S x₂ x₁)))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, Fintype.sum_prod_type]

private def shadowWeight {n : ℕ} (T : Finset (Fin n)) (i : Fin n) (a : Fin 4) : ℝ :=
  if a = 0 then (if i ∈ T then 1 else 3) else (if i ∈ T then -1 else 1)

private lemma shadow_identity {n : ℕ} (T : Finset (Fin n)) (ψ : (Fin n → Fin 2) → ℂ) :
    Finset.sum Finset.univ (fun w : Fin n → Fin 4 =>
      (Finset.prod Finset.univ (fun i : Fin n => shadowWeight T i (w i))) *
        ‖expVal ψ w‖ ^ 2) =
    Finset.sum Finset.univ (fun x₁ : Fin n → Fin 2 =>
      Finset.sum Finset.univ (fun x₂ : Fin n → Fin 2 =>
        ‖projT T ψ x₁ x₂‖ ^ 2)) := by
  apply Complex.ofReal_injective
  rw [sum_projT_norm_sq]
  simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod, norm_sq_expVal_eq]
  have hexp : ∀ w : Fin n → Fin 4,
      (Finset.prod Finset.univ (fun i : Fin n => (shadowWeight T i (w i) : ℂ))) *
        (expVal ψ w * expVal ψ w) =
      Finset.sum Finset.univ (fun x₁ : Fin n → Fin 2 =>
        Finset.sum Finset.univ (fun y₁ : Fin n → Fin 2 =>
          Finset.sum Finset.univ (fun x₂ : Fin n → Fin 2 =>
            Finset.sum Finset.univ (fun y₂ : Fin n → Fin 2 =>
              star (ψ x₁) * ψ y₁ * star (ψ x₂) * ψ y₂ *
                Finset.prod Finset.univ (fun i : Fin n =>
                  (shadowWeight T i (w i) : ℂ) *
                    pauliEntry (w i) (x₁ i) (y₁ i) * pauliEntry (w i) (x₂ i) (y₂ i)))))) := by
    intro w
    unfold expVal
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    simp_rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext x₁
    rw [Finset.sum_comm]
    arg 2; ext y₁
    rw [Finset.sum_comm]
    arg 2; ext x₂
    rw [Finset.sum_comm]
    arg 2; ext y₂
    rw [← Finset.mul_sum]
  have hinner : ∀ x₁ y₁ x₂ y₂ : Fin n → Fin 2,
      Finset.sum Finset.univ (fun w : Fin n → Fin 4 =>
        Finset.prod Finset.univ (fun i : Fin n =>
          (shadowWeight T i (w i) : ℂ) *
            pauliEntry (w i) (x₁ i) (y₁ i) * pauliEntry (w i) (x₂ i) (y₂ i))) =
      (2 : ℂ) ^ n * Finset.sum Finset.univ (fun S : Finset (Fin n) =>
        ((-1 : ℂ) ^ (S ∩ T).card) *
          (if y₁ = swapOn S x₁ x₂ ∧ y₂ = swapOn S x₂ x₁ then 1 else 0)) := by
    intro x₁ y₁ x₂ y₂
    rw [← Fintype.prod_sum (fun i a =>
      (shadowWeight T i a : ℂ) * pauliEntry a (x₁ i) (y₁ i) * pauliEntry a (x₂ i) (y₂ i))]
    have hfac : ∀ i : Fin n,
        Finset.sum Finset.univ (fun a : Fin 4 =>
          (shadowWeight T i a : ℂ) * pauliEntry a (x₁ i) (y₁ i) * pauliEntry a (x₂ i) (y₂ i)) =
        2 * ((if i ∈ T then (-1 : ℂ) else 1) * (if x₁ i = y₂ i ∧ x₂ i = y₁ i then 1 else 0) +
          (if x₁ i = y₁ i ∧ x₂ i = y₂ i then 1 else 0)) := by
      intro i
      by_cases hi : i ∈ T
      · have h := pauli_weight_sum (1 : ℂ) (-1 : ℂ) (x₁ i) (x₂ i) (y₁ i) (y₂ i)
        have hcast : ∀ a : Fin 4, (shadowWeight T i a : ℂ) = if a = 0 then 1 else -1 := by
          intro a; unfold shadowWeight; simp [hi]; split_ifs <;> simp
        simp_rw [hcast]; simp only [hi, ite_true]
        rw [h]; ring
      · have h := pauli_weight_sum (3 : ℂ) (1 : ℂ) (x₁ i) (x₂ i) (y₁ i) (y₂ i)
        have hcast : ∀ a : Fin 4, (shadowWeight T i a : ℂ) = if a = 0 then 3 else 1 := by
          intro a; unfold shadowWeight; simp [hi]; split_ifs <;> simp
        simp_rw [hcast]; simp only [hi, ite_false]
        rw [h]; ring
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_mul_distrib]
    have hsign : Finset.prod S (fun i : Fin n => if i ∈ T then (-1 : ℂ) else 1) =
        (-1 : ℂ) ^ (S ∩ T).card := by
      have hfe : S.filter (fun i => i ∈ T) = S ∩ T := by ext i; simp
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hfe]
    rw [hsign, mul_assoc]
    congr 1
    by_cases hcond : y₁ = swapOn S x₁ x₂ ∧ y₂ = swapOn S x₂ x₁
    · have hite : (if y₁ = swapOn S x₁ x₂ ∧ y₂ = swapOn S x₂ x₁ then (1 : ℂ) else 0) = 1 := by simp [hcond]
      rw [hite]
      have hA : Finset.prod S (fun i : Fin n =>
          if x₁ i = y₂ i ∧ x₂ i = y₁ i then (1 : ℂ) else 0) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have h1 : x₁ i = y₂ i ∧ x₂ i = y₁ i :=
          ⟨by rw [hcond.2]; simp [swapOn, hi], by rw [hcond.1]; simp [swapOn, hi]⟩
        simp [h1]
      have hB : Finset.prod (Finset.univ \ S) (fun i : Fin n =>
          if x₁ i = y₁ i ∧ x₂ i = y₂ i then (1 : ℂ) else 0) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
        have h1 : x₁ i = y₁ i ∧ x₂ i = y₂ i :=
          ⟨by rw [hcond.1]; simp [swapOn, hni], by rw [hcond.2]; simp [swapOn, hni]⟩
        simp [h1]
      rw [hA, hB, mul_one]
    · have hite : (if y₁ = swapOn S x₁ x₂ ∧ y₂ = swapOn S x₂ x₁ then (1 : ℂ) else 0) = 0 := by simp [hcond]
      rw [hite]
      have hex : ∃ i : Fin n, ¬(y₁ i = swapOn S x₁ x₂ i ∧ y₂ i = swapOn S x₂ x₁ i) := by
        by_contra hall; push Not at hall; apply hcond
        exact ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
      rcases hex with ⟨i, hi⟩
      by_cases hiS : i ∈ S
      · have hA : Finset.prod S (fun j : Fin n =>
            if x₁ j = y₂ j ∧ x₂ j = y₁ j then (1 : ℂ) else 0) = 0 := by
          refine Finset.prod_eq_zero hiS ?_
          have hn : ¬(x₁ i = y₂ i ∧ x₂ i = y₁ i) := by
            intro h; apply hi
            exact ⟨by simp [swapOn, hiS, h.2], by simp [swapOn, hiS, h.1]⟩
          simp [hn]
        rw [hA, zero_mul]
      · have hB : Finset.prod (Finset.univ \ S) (fun j : Fin n =>
            if x₁ j = y₁ j ∧ x₂ j = y₂ j then (1 : ℂ) else 0) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩) ?_
          have hn : ¬(x₁ i = y₁ i ∧ x₂ i = y₂ i) := by
            intro h; apply hi
            exact ⟨by simp [swapOn, hiS, h.1], by simp [swapOn, hiS, h.2]⟩
          simp [hn]
        rw [hB, mul_zero]
  simp_rw [hinner]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [Finset.mul_sum]
  calc Finset.sum Finset.univ (fun y₁ : Fin n → Fin 2 =>
        Finset.sum Finset.univ (fun y₂ : Fin n → Fin 2 =>
          star (ψ x₁) * ψ y₁ * star (ψ x₂) * ψ y₂ *
            ((2 : ℂ) ^ n * Finset.sum Finset.univ (fun S : Finset (Fin n) =>
              ((-1 : ℂ) ^ (S ∩ T).card) *
                (if y₁ = swapOn S x₁ x₂ ∧ y₂ = swapOn S x₂ x₁ then 1 else 0)))))
      = Finset.sum Finset.univ (fun S : Finset (Fin n) =>
          Finset.sum Finset.univ (fun y₁ : Fin n → Fin 2 =>
            Finset.sum Finset.univ (fun y₂ : Fin n → Fin 2 =>
              if y₁ = swapOn S x₁ x₂ ∧ y₂ = swapOn S x₂ x₁ then
                (2 : ℂ) ^ n * (((-1 : ℂ) ^ (S ∩ T).card) * star (ψ x₁) * star (ψ x₂) *
                  ψ y₁ * ψ y₂)
              else 0))) := by
        have h1 : ∀ y₁ y₂,
            star (ψ x₁) * ψ y₁ * star (ψ x₂) * ψ y₂ *
              ((2 : ℂ) ^ n * Finset.sum Finset.univ (fun S : Finset (Fin n) =>
                ((-1 : ℂ) ^ (S ∩ T).card) *
                  (if y₁ = swapOn S x₁ x₂ ∧ y₂ = swapOn S x₂ x₁ then 1 else 0))) =
            Finset.sum Finset.univ (fun S : Finset (Fin n) =>
              if y₁ = swapOn S x₁ x₂ ∧ y₂ = swapOn S x₂ x₁ then
                (2 : ℂ) ^ n * (((-1 : ℂ) ^ (S ∩ T).card) * star (ψ x₁) * star (ψ x₂) *
                  ψ y₁ * ψ y₂)
              else 0) := by
          intro y₁ y₂
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => ?_
          split_ifs <;> ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext y₂
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.sum_comm]
    _ = Finset.sum Finset.univ (fun S : Finset (Fin n) =>
          (2 : ℂ) ^ n * (((-1 : ℂ) ^ (S ∩ T).card) * star (ψ x₁) * star (ψ x₂) *
            ψ (swapOn S x₁ x₂) * ψ (swapOn S x₂ x₁))) := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.sum_eq_single (swapOn S x₁ x₂)]
        · rw [Finset.sum_eq_single (swapOn S x₂ x₁)]
          · simp
          · intro y₂ _ hy₂; simp [hy₂]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y₁ _ hy₁
          refine Finset.sum_eq_zero fun y₂ _ => ?_
          simp [hy₁]
        · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_all_expVal_sq {n : ℕ} (ψ : (Fin n → Fin 2) → ℂ) :
    Finset.sum Finset.univ (fun w : Fin n → Fin 4 => ‖expVal ψ w‖ ^ 2) =
    (2 : ℝ) ^ n * (Finset.sum Finset.univ (fun x : Fin n → Fin 2 => ‖ψ x‖ ^ 2)) ^ 2 := by
  apply Complex.ofReal_injective
  simp_rw [Complex.ofReal_sum, norm_sq_expVal_eq, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  have hexp : ∀ w : Fin n → Fin 4,
      expVal ψ w * expVal ψ w =
      Finset.sum Finset.univ (fun x₁ : Fin n → Fin 2 =>
        Finset.sum Finset.univ (fun y₁ : Fin n → Fin 2 =>
          Finset.sum Finset.univ (fun x₂ : Fin n → Fin 2 =>
            Finset.sum Finset.univ (fun y₂ : Fin n → Fin 2 =>
              star (ψ x₁) * ψ y₁ * star (ψ x₂) * ψ y₂ *
                Finset.prod Finset.univ (fun i : Fin n =>
                  pauliEntry (w i) (x₁ i) (y₁ i) * pauliEntry (w i) (x₂ i) (y₂ i)))))) := by
    intro w
    unfold expVal
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    simp_rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext x₁
    rw [Finset.sum_comm]
    arg 2; ext y₁
    rw [Finset.sum_comm]
    arg 2; ext x₂
    rw [Finset.sum_comm]
    arg 2; ext y₂
    rw [← Finset.mul_sum]
  have hinner : ∀ x₁ y₁ x₂ y₂ : Fin n → Fin 2,
      Finset.sum Finset.univ (fun w : Fin n → Fin 4 =>
        Finset.prod Finset.univ (fun i : Fin n =>
          pauliEntry (w i) (x₁ i) (y₁ i) * pauliEntry (w i) (x₂ i) (y₂ i))) =
      (2 : ℂ) ^ n * (if y₁ = x₂ ∧ y₂ = x₁ then 1 else 0) := by
    intro x₁ y₁ x₂ y₂
    rw [← Fintype.prod_sum (fun i a =>
      pauliEntry a (x₁ i) (y₁ i) * pauliEntry a (x₂ i) (y₂ i))]
    have hfac : ∀ i : Fin n,
        Finset.sum Finset.univ (fun a : Fin 4 =>
          pauliEntry a (x₁ i) (y₁ i) * pauliEntry a (x₂ i) (y₂ i)) =
        2 * (if x₁ i = y₂ i ∧ x₂ i = y₁ i then 1 else 0) := by
      intro i
      have h := pauli_weight_sum (1 : ℂ) (1 : ℂ) (x₁ i) (x₂ i) (y₁ i) (y₂ i)
      simpa [sub_self, zero_mul, zero_add] using h
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    by_cases hc : y₁ = x₂ ∧ y₂ = x₁
    · have hite : (if y₁ = x₂ ∧ y₂ = x₁ then (1 : ℂ) else 0) = 1 := by simp [hc]
      rw [hite]
      refine Finset.prod_eq_one fun i _ => ?_
      rw [hc.1, hc.2]; simp
    · have hite : (if y₁ = x₂ ∧ y₂ = x₁ then (1 : ℂ) else 0) = 0 := by simp [hc]
      rw [hite]
      have hex : ∃ i : Fin n, ¬(x₁ i = y₂ i ∧ x₂ i = y₁ i) := by
        by_contra hall; push Not at hall; apply hc
        exact ⟨funext fun i => (hall i).2.symm, funext fun i => (hall i).1.symm⟩
      rcases hex with ⟨i, hi⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hi]
  simp_rw [hinner]
  rw [sq, Complex.ofReal_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, norm_sq_complex_eq_star_mul]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [Finset.sum_eq_single x₂]
  · rw [Finset.sum_eq_single x₁]
    · simp; ring
    · intro y₂ _ hy₂; simp [hy₂]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y₁ _ hy₁
    refine Finset.sum_eq_zero fun y₂ _ => ?_
    simp [hy₁]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sectorLengthN_zero {n : ℕ} (ψ : (Fin n → Fin 2) → ℂ) :
    sectorLengthN ψ 0 = (Finset.sum Finset.univ (fun x : Fin n → Fin 2 => ‖ψ x‖ ^ 2)) ^ 2 := by
  unfold sectorLengthN
  have hfilt : (Finset.univ.filter fun word : Fin n → Fin 4 =>
      (Finset.univ.filter fun i : Fin n => word i ≠ 0).card = 0) = {fun _ => 0} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h; funext i; by_contra hi; exact h trivial hi
    · intro h i _; simp [h]
  rw [hfilt, Finset.sum_singleton]
  have hexp : expVal ψ (fun _ => 0) =
      ((Finset.sum Finset.univ (fun x : Fin n → Fin 2 => ‖ψ x‖ ^ 2) : ℝ) : ℂ) := by
    unfold expVal
    simp_rw [Complex.ofReal_sum, norm_sq_complex_eq_star_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · have hprod : Finset.prod Finset.univ (fun i : Fin n => pauliEntry 0 (x i) (x i)) = 1 :=
        Finset.prod_eq_one fun i _ => by simp [pauliEntry]
      rw [hprod, mul_one]
    · intro y _ hy
      have hex : ∃ i : Fin n, x i ≠ y i := by
        by_contra hall; push Not at hall; exact hy (funext fun i => (hall i).symm)
      rcases hex with ⟨i, hi⟩
      have hprod : Finset.prod Finset.univ (fun j : Fin n => pauliEntry 0 (x j) (y j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [pauliEntry, hi])
      rw [hprod, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hexp, Complex.norm_real, Real.norm_of_nonneg
    (Finset.sum_nonneg fun x _ => sq_nonneg _)]

private lemma sum_sectorLengthN {n : ℕ} (ψ : (Fin n → Fin 2) → ℂ) :
    Finset.sum (Finset.range (n + 1)) (fun m => sectorLengthN ψ m) =
    Finset.sum Finset.univ (fun w : Fin n → Fin 4 => ‖expVal ψ w‖ ^ 2) := by
  unfold sectorLengthN
  rw [← Finset.sum_biUnion]
  · congr 1
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact ⟨(Finset.univ.filter fun i : Fin n => w i ≠ 0).card,
      Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp)), rfl⟩
  · intro m₁ _ m₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)

private lemma sectorLengthN_one_qubit (φ : (Fin 1 → Fin 2) → ℂ) :
    sectorLengthN φ 1 = (Finset.sum Finset.univ (fun x : Fin 1 → Fin 2 => ‖φ x‖ ^ 2)) ^ 2 := by
  have h1 := sum_sectorLengthN φ
  rw [Finset.sum_range_succ, Finset.sum_range_one, sum_all_expVal_sq, sectorLengthN_zero] at h1
  linarith

private lemma sectorLengthN_three_qubit (φ : (Fin 3 → Fin 2) → ℂ) :
    sectorLengthN φ 2 = 3 * (Finset.sum Finset.univ (fun x : Fin 3 → Fin 2 => ‖φ x‖ ^ 2)) ^ 2 := by
  have h1 := sum_sectorLengthN φ
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    sum_all_expVal_sq, sectorLengthN_zero] at h1
  have h2 := shadow_identity (Finset.univ : Finset (Fin 3)) φ
  have hzero : Finset.sum Finset.univ (fun x₁ : Fin 3 → Fin 2 =>
      Finset.sum Finset.univ (fun x₂ : Fin 3 → Fin 2 =>
        ‖projT (Finset.univ : Finset (Fin 3)) φ x₁ x₂‖ ^ 2)) = 0 := by
    refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => ?_
    rw [projT_odd_eq_zero Finset.univ (by simp; decide) φ x₁ x₂, norm_zero, sq, mul_zero]
  rw [hzero] at h2
  have hsplit : Finset.sum Finset.univ (fun w : Fin 3 → Fin 4 =>
      (Finset.prod Finset.univ (fun i : Fin 3 => shadowWeight Finset.univ i (w i))) *
        ‖expVal φ w‖ ^ 2) =
      sectorLengthN φ 0 - sectorLengthN φ 1 + sectorLengthN φ 2 - sectorLengthN φ 3 := by
    have hcoeff : ∀ w : Fin 3 → Fin 4,
        Finset.prod Finset.univ (fun i : Fin 3 => shadowWeight Finset.univ i (w i)) =
        (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin 3 => w i ≠ 0).card := by
      intro w
      have hite : ∀ i : Fin 3, shadowWeight Finset.univ i (w i) =
          if w i ≠ 0 then (-1 : ℝ) else 1 := by
        intro i; unfold shadowWeight; by_cases hw : w i = 0 <;> simp [hw]
      simp_rw [hite]; rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    simp_rw [hcoeff]
    have hpart : (Finset.univ : Finset (Fin 3 → Fin 4)) =
        (Finset.range 4).biUnion (fun m =>
          Finset.univ.filter fun w : Fin 3 → Fin 4 =>
            (Finset.univ.filter fun i : Fin 3 => w i ≠ 0).card = m) := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and, true_iff]
      exact ⟨(Finset.univ.filter fun i : Fin 3 => w i ≠ 0).card,
        Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp)), rfl⟩
    conv_lhs => rw [hpart]
    rw [Finset.sum_biUnion]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have hterm : ∀ m, Finset.sum
          (Finset.univ.filter fun w : Fin 3 → Fin 4 =>
            (Finset.univ.filter fun i : Fin 3 => w i ≠ 0).card = m)
          (fun w => (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin 3 => w i ≠ 0).card *
            ‖expVal φ w‖ ^ 2) = (-1 : ℝ) ^ m * sectorLengthN φ m := by
        intro m
        unfold sectorLengthN
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        rw [hw]
      rw [hterm 0, hterm 1, hterm 2, hterm 3]
      ring
    · intro m₁ _ m₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w h1' h2'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
      exact hne (h1'.symm.trans h2')
  rw [hsplit, sectorLengthN_zero] at h2
  linarith


private def shadowCoeff5 (k m : ℕ) : ℝ :=
  Finset.sum (Finset.univ.filter fun T : Finset (Fin 5) => T.card = k) (fun T =>
    Finset.prod Finset.univ (fun i : Fin 5 =>
      if i.val < m then (if i ∈ T then (-1 : ℝ) else 1) else (if i ∈ T then 1 else 3)))

private lemma shadow_sum_card_eq (k : ℕ) (w : Fin 5 → Fin 4) :
    Finset.sum (Finset.univ.filter fun T : Finset (Fin 5) => T.card = k) (fun T =>
      Finset.prod Finset.univ (fun i : Fin 5 => shadowWeight T i (w i))) =
    shadowCoeff5 k (Finset.univ.filter fun i : Fin 5 => w i ≠ 0).card := by
  set A : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 => w i ≠ 0
  set m : ℕ := A.card
  set B : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 => i.val < m
  have hm_le : m ≤ 5 := le_trans (Finset.card_filter_le _ _) (by simp)
  have hBcard : B.card = m := by
    have h1 : B = (Finset.univ.filter fun i : Fin 5 => i.val < m) := rfl
    rw [h1]
    have : (Finset.univ.filter fun i : Fin 5 => i.val < m).card = m := by
      have hbij : Finset.card (Finset.univ.filter fun i : Fin 5 => i.val < m) =
          Finset.card (Finset.range m) := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · intro i _ j _ h; exact Fin.ext h
        · intro x hx
          have hxm : x < m := Finset.mem_range.mp hx
          exact ⟨⟨x, lt_of_lt_of_le hxm hm_le⟩, by simp [hxm], rfl⟩
      rw [hbij, Finset.card_range]
    exact this
  have hAB : Fintype.card {i : Fin 5 // i ∈ A} = Fintype.card {i : Fin 5 // i ∈ B} := by
    simp [Fintype.card_coe, hBcard, m]
  have hABc : Fintype.card {i : Fin 5 // i ∉ A} = Fintype.card {i : Fin 5 // i ∉ B} := by
    have hA' : Fintype.card {i : Fin 5 // i ∉ A} = 5 - m := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    have hB' : Fintype.card {i : Fin 5 // i ∉ B} = 5 - m := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hBcard]
    rw [hA', hB']
  let e1 : {i : Fin 5 // i ∈ A} ≃ {i : Fin 5 // i ∈ B} := Fintype.equivOfCardEq hAB
  let e2 : {i : Fin 5 // i ∉ A} ≃ {i : Fin 5 // i ∉ B} := Fintype.equivOfCardEq hABc
  let σ : Equiv.Perm (Fin 5) :=
    (Equiv.sumCompl (· ∈ A)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ B)))
  have hσ_mem : ∀ i : Fin 5, σ i ∈ B ↔ i ∈ A := by
    intro i
    by_cases hi : i ∈ A
    · have : σ i = (e1 ⟨i, hi⟩).val := by
        simp [σ, Equiv.sumCompl_symm_apply_of_pos hi]
      rw [this]
      exact ⟨fun _ => hi, fun _ => (e1 ⟨i, hi⟩).property⟩
    · have : σ i = (e2 ⟨i, hi⟩).val := by
        simp [σ, Equiv.sumCompl_symm_apply_of_neg hi]
      rw [this]
      exact ⟨fun h => absurd h (e2 ⟨i, hi⟩).property, fun h => absurd h hi⟩
  let eT : Equiv.Perm (Finset (Fin 5)) :=
    ⟨fun T => T.map σ.toEmbedding, fun T => T.map σ.symm.toEmbedding,
     fun T => by ext x; simp, fun T => by ext x; simp⟩
  unfold shadowCoeff5
  refine Finset.sum_equiv eT ?_ ?_
  · intro T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eT, Equiv.coe_fn_mk,
      Finset.card_map]
  · intro T _
    simp only [eT, Equiv.coe_fn_mk]
    refine Finset.prod_equiv σ (by simp) fun i _ => ?_
    unfold shadowWeight
    have hm1 : (σ i).val < m ↔ w i ≠ 0 := by
      have := hσ_mem i
      simpa [A, B] using this
    have hm2 : σ i ∈ T.map σ.toEmbedding ↔ i ∈ T := by simp
    by_cases hw : w i = 0
    · have hlt : ¬ (σ i).val < m := by rw [hm1]; exact not_not.mpr hw
      simp [hw, hlt]
    · have hlt : (σ i).val < m := hm1.mpr hw
      simp [hw, hlt]

private lemma shadow_k_sum (k : ℕ) (ψ : (Fin 5 → Fin 2) → ℂ) :
    Finset.sum (Finset.range 6) (fun m => shadowCoeff5 k m * sectorLengthN ψ m) =
    Finset.sum (Finset.univ.filter fun T : Finset (Fin 5) => T.card = k) (fun T =>
      Finset.sum Finset.univ (fun x₁ : Fin 5 → Fin 2 =>
        Finset.sum Finset.univ (fun x₂ : Fin 5 → Fin 2 =>
          ‖projT T ψ x₁ x₂‖ ^ 2))) := by
  have h1 : Finset.sum (Finset.univ.filter fun T : Finset (Fin 5) => T.card = k) (fun T =>
      Finset.sum Finset.univ (fun x₁ : Fin 5 → Fin 2 =>
        Finset.sum Finset.univ (fun x₂ : Fin 5 → Fin 2 =>
          ‖projT T ψ x₁ x₂‖ ^ 2))) =
      Finset.sum Finset.univ (fun w : Fin 5 → Fin 4 =>
        shadowCoeff5 k (Finset.univ.filter fun i : Fin 5 => w i ≠ 0).card *
          ‖expVal ψ w‖ ^ 2) := by
    simp_rw [← shadow_identity]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_mul, shadow_sum_card_eq]
  rw [h1]
  have hpart : (Finset.univ : Finset (Fin 5 → Fin 4)) =
      (Finset.range 6).biUnion (fun m =>
        Finset.univ.filter fun w : Fin 5 → Fin 4 =>
          (Finset.univ.filter fun i : Fin 5 => w i ≠ 0).card = m) := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and, true_iff]
    exact ⟨(Finset.univ.filter fun i : Fin 5 => w i ≠ 0).card,
      Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp)), rfl⟩
  conv_rhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun m _ => ?_
    unfold sectorLengthN
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [hw]
  · intro m₁ _ m₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w h1' h2'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
    exact hne (h1'.symm.trans h2')

private lemma shadowCoeff5_eq_cast (k m : ℕ) :
    shadowCoeff5 k m =
    ((Finset.sum (Finset.univ.filter fun T : Finset (Fin 5) => T.card = k) (fun T =>
      Finset.prod Finset.univ (fun i : Fin 5 =>
        if i.val < m then (if i ∈ T then (-1 : ℤ) else 1) else (if i ∈ T then 1 else 3))) : ℤ) : ℝ) := by
  unfold shadowCoeff5
  push_cast
  refine Finset.sum_congr rfl fun T _ => Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> norm_num

private lemma shadow_eq_1 (ψ : (Fin 5 → Fin 2) → ℂ) :
    405 * sectorLengthN ψ 0 + 27 * sectorLengthN ψ 1 - 27 * sectorLengthN ψ 2 -
      21 * sectorLengthN ψ 3 - 11 * sectorLengthN ψ 4 - 5 * sectorLengthN ψ 5 = 0 := by
  have h := shadow_k_sum 1 ψ
  have h0 : Finset.sum (Finset.univ.filter fun T : Finset (Fin 5) => T.card = 1) (fun T =>
      Finset.sum Finset.univ (fun x₁ : Fin 5 → Fin 2 =>
        Finset.sum Finset.univ (fun x₂ : Fin 5 → Fin 2 =>
          ‖projT T ψ x₁ x₂‖ ^ 2))) = 0 := by
    refine Finset.sum_eq_zero fun T hT => Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    rw [projT_odd_eq_zero T (by rw [hT]; decide) ψ x₁ x₂, norm_zero, sq, mul_zero]
  rw [h0] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, shadowCoeff5_eq_cast] at h
  have c0 : shadowCoeff5 1 0 = 405 := by rw [shadowCoeff5_eq_cast]; norm_cast
  have c1 : shadowCoeff5 1 1 = 27 := by rw [shadowCoeff5_eq_cast]; norm_cast
  have c2 : shadowCoeff5 1 2 = -27 := by rw [shadowCoeff5_eq_cast]; norm_cast
  have c3 : shadowCoeff5 1 3 = -21 := by rw [shadowCoeff5_eq_cast]; norm_cast
  have c4 : shadowCoeff5 1 4 = -11 := by rw [shadowCoeff5_eq_cast]; norm_cast
  have c5 : shadowCoeff5 1 5 = -5 := by rw [shadowCoeff5_eq_cast]; norm_cast
  simp only [← shadowCoeff5_eq_cast] at h
  rw [c0, c1, c2, c3, c4, c5] at h
  linarith

private lemma shadow_eq_3 (ψ : (Fin 5 → Fin 2) → ℂ) :
    90 * sectorLengthN ψ 0 - 42 * sectorLengthN ψ 1 + 10 * sectorLengthN ψ 2 +
      6 * sectorLengthN ψ 3 - 6 * sectorLengthN ψ 4 - 10 * sectorLengthN ψ 5 = 0 := by
  have h := shadow_k_sum 3 ψ
  have h0 : Finset.sum (Finset.univ.filter fun T : Finset (Fin 5) => T.card = 3) (fun T =>
      Finset.sum Finset.univ (fun x₁ : Fin 5 → Fin 2 =>
        Finset.sum Finset.univ (fun x₂ : Fin 5 → Fin 2 =>
          ‖projT T ψ x₁ x₂‖ ^ 2))) = 0 := by
    refine Finset.sum_eq_zero fun T hT => Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    rw [projT_odd_eq_zero T (by rw [hT]; decide) ψ x₁ x₂, norm_zero, sq, mul_zero]
  rw [h0] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have c0 : shadowCoeff5 3 0 = 90 := by rw [shadowCoeff5_eq_cast]; norm_cast
  have c1 : shadowCoeff5 3 1 = -42 := by rw [shadowCoeff5_eq_cast]; norm_cast
  have c2 : shadowCoeff5 3 2 = 10 := by rw [shadowCoeff5_eq_cast]; norm_cast
  have c3 : shadowCoeff5 3 3 = 6 := by rw [shadowCoeff5_eq_cast]; norm_cast
  have c4 : shadowCoeff5 3 4 = -6 := by rw [shadowCoeff5_eq_cast]; norm_cast
  have c5 : shadowCoeff5 3 5 = -10 := by rw [shadowCoeff5_eq_cast]; norm_cast
  rw [c0, c1, c2, c3, c4, c5] at h
  linarith

private lemma shadow_eq_5 (ψ : (Fin 5 → Fin 2) → ℂ) :
    sectorLengthN ψ 0 - sectorLengthN ψ 1 + sectorLengthN ψ 2 -
      sectorLengthN ψ 3 + sectorLengthN ψ 4 - sectorLengthN ψ 5 = 0 := by
  have h := shadow_k_sum 5 ψ
  have h0 : Finset.sum (Finset.univ.filter fun T : Finset (Fin 5) => T.card = 5) (fun T =>
      Finset.sum Finset.univ (fun x₁ : Fin 5 → Fin 2 =>
        Finset.sum Finset.univ (fun x₂ : Fin 5 → Fin 2 =>
          ‖projT T ψ x₁ x₂‖ ^ 2))) = 0 := by
    refine Finset.sum_eq_zero fun T hT => Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    rw [projT_odd_eq_zero T (by rw [hT]; decide) ψ x₁ x₂, norm_zero, sq, mul_zero]
  rw [h0] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have c0 : shadowCoeff5 5 0 = 1 := by rw [shadowCoeff5_eq_cast]; norm_cast
  have c1 : shadowCoeff5 5 1 = -1 := by rw [shadowCoeff5_eq_cast]; norm_cast
  have c2 : shadowCoeff5 5 2 = 1 := by rw [shadowCoeff5_eq_cast]; norm_cast
  have c3 : shadowCoeff5 5 3 = -1 := by rw [shadowCoeff5_eq_cast]; norm_cast
  have c4 : shadowCoeff5 5 4 = 1 := by rw [shadowCoeff5_eq_cast]; norm_cast
  have c5 : shadowCoeff5 5 5 = -1 := by rw [shadowCoeff5_eq_cast]; norm_cast
  rw [c0, c1, c2, c3, c4, c5] at h
  linarith

private lemma shadow_eq_4 (ψ : (Fin 5 → Fin 2) → ℂ) :
    15 * sectorLengthN ψ 0 - 11 * sectorLengthN ψ 1 + 7 * sectorLengthN ψ 2 -
      3 * sectorLengthN ψ 3 - sectorLengthN ψ 4 + 5 * sectorLengthN ψ 5 =
    Finset.sum (Finset.univ.filter fun T : Finset (Fin 5) => T.card = 4) (fun T =>
      Finset.sum Finset.univ (fun x₁ : Fin 5 → Fin 2 =>
        Finset.sum Finset.univ (fun x₂ : Fin 5 → Fin 2 =>
          ‖projT T ψ x₁ x₂‖ ^ 2))) := by
  have h := shadow_k_sum 4 ψ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  have c0 : shadowCoeff5 4 0 = 15 := by rw [shadowCoeff5_eq_cast]; norm_cast
  have c1 : shadowCoeff5 4 1 = -11 := by rw [shadowCoeff5_eq_cast]; norm_cast
  have c2 : shadowCoeff5 4 2 = 7 := by rw [shadowCoeff5_eq_cast]; norm_cast
  have c3 : shadowCoeff5 4 3 = -3 := by rw [shadowCoeff5_eq_cast]; norm_cast
  have c4 : shadowCoeff5 4 4 = -1 := by rw [shadowCoeff5_eq_cast]; norm_cast
  have c5 : shadowCoeff5 4 5 = 5 := by rw [shadowCoeff5_eq_cast]; norm_cast
  rw [c0, c1, c2, c3, c4, c5] at h
  linarith

private lemma five_qubit_relations (ψ : (Fin 5 → Fin 2) → ℂ)
    (hnorm : Finset.sum Finset.univ (fun x => ‖ψ x‖ ^ 2) = 1) :
    sectorLengthN ψ 3 = 10 + 2 * sectorLengthN ψ 1 - sectorLengthN ψ 2 ∧
    sectorLengthN ψ 4 = 15 - sectorLengthN ψ 2 ∧
    sectorLengthN ψ 5 = 6 - 3 * sectorLengthN ψ 1 + sectorLengthN ψ 2 ∧
    16 * (sectorLengthN ψ 2 - 2 * sectorLengthN ψ 1) =
      Finset.sum (Finset.univ.filter fun T : Finset (Fin 5) => T.card = 4) (fun T =>
        Finset.sum Finset.univ (fun x₁ : Fin 5 → Fin 2 =>
          Finset.sum Finset.univ (fun x₂ : Fin 5 → Fin 2 =>
            ‖projT T ψ x₁ x₂‖ ^ 2))) := by
  have h0 : sectorLengthN ψ 0 = 1 := by rw [sectorLengthN_zero, hnorm]; norm_num
  have h1 := shadow_eq_1 ψ
  have h3 := shadow_eq_3 ψ
  have h5 := shadow_eq_5 ψ
  have h4 := shadow_eq_4 ψ
  rw [h0] at h1 h3 h5 h4
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma cauchy_schwarz_slice {ι : Type*} [Fintype ι] {n : ℕ}
    (φ : ι → (Fin n → Fin 2) → ℂ) (W : Finset (Fin n → Fin 4)) (C : ℝ)
    (hbound : ∀ u : ι, Finset.sum W (fun w => ‖expVal (φ u) w‖ ^ 2) ≤
      C * (Finset.sum Finset.univ (fun x : Fin n → Fin 2 => ‖φ u x‖ ^ 2)) ^ 2) :
    Finset.sum W (fun w => ‖Finset.sum Finset.univ (fun u : ι => expVal (φ u) w)‖ ^ 2) ≤
    C * (Finset.sum Finset.univ (fun u : ι =>
      Finset.sum Finset.univ (fun x : Fin n → Fin 2 => ‖φ u x‖ ^ 2))) ^ 2 := by
  set N : ι → ℝ := fun u => Finset.sum Finset.univ (fun x : Fin n → Fin 2 => ‖φ u x‖ ^ 2)
  have hN_nonneg : ∀ u, 0 ≤ N u := fun u => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hexp_zero : ∀ u w, N u = 0 → expVal (φ u) w = 0 := by
    intro u w hNu
    have hφ0 : ∀ x, φ u x = 0 := by
      intro x
      have hx : ‖φ u x‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg _)).mp hNu x (Finset.mem_univ x)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
    unfold expVal
    exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by simp [hφ0 x]
  have hstep : ∀ w ∈ W,
      ‖Finset.sum Finset.univ (fun u : ι => expVal (φ u) w)‖ ^ 2 ≤
      (Finset.sum Finset.univ N) *
        Finset.sum Finset.univ (fun u : ι => if N u = 0 then 0 else ‖expVal (φ u) w‖ ^ 2 / N u) := by
    intro w _
    have htri : ‖Finset.sum Finset.univ (fun u : ι => expVal (φ u) w)‖ ^ 2 ≤
        (Finset.sum Finset.univ (fun u : ι => ‖expVal (φ u) w‖)) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun u => Real.sqrt (N u))
      (fun u => if N u = 0 then 0 else ‖expVal (φ u) w‖ / Real.sqrt (N u))
    have hEq1 : Finset.sum Finset.univ (fun u : ι =>
        Real.sqrt (N u) * (if N u = 0 then 0 else ‖expVal (φ u) w‖ / Real.sqrt (N u))) =
        Finset.sum Finset.univ (fun u : ι => ‖expVal (φ u) w‖) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : N u = 0
      · simp [hu, hexp_zero u w hu]
      · have hpos : 0 < Real.sqrt (N u) :=
          Real.sqrt_pos.mpr (lt_of_le_of_ne (hN_nonneg u) (Ne.symm hu))
        simp [hu, mul_div_cancel₀ _ (ne_of_gt hpos)]
    have hEq2 : Finset.sum Finset.univ (fun u : ι => (Real.sqrt (N u)) ^ 2) =
        Finset.sum Finset.univ N :=
      Finset.sum_congr rfl fun u _ => Real.sq_sqrt (hN_nonneg u)
    have hEq3 : Finset.sum Finset.univ (fun u : ι =>
        (if N u = 0 then 0 else ‖expVal (φ u) w‖ / Real.sqrt (N u)) ^ 2) =
        Finset.sum Finset.univ (fun u : ι => if N u = 0 then 0 else ‖expVal (φ u) w‖ ^ 2 / N u) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : N u = 0
      · simp [hu]
      · simp [hu, div_pow, Real.sq_sqrt (hN_nonneg u)]
    rw [hEq1, hEq2, hEq3] at hcs
    exact le_trans htri hcs
  calc Finset.sum W (fun w => ‖Finset.sum Finset.univ (fun u : ι => expVal (φ u) w)‖ ^ 2)
      ≤ Finset.sum W (fun w => (Finset.sum Finset.univ N) *
          Finset.sum Finset.univ (fun u : ι =>
            if N u = 0 then 0 else ‖expVal (φ u) w‖ ^ 2 / N u)) := Finset.sum_le_sum hstep
    _ = (Finset.sum Finset.univ N) *
          Finset.sum Finset.univ (fun u : ι =>
            Finset.sum W (fun w => if N u = 0 then 0 else ‖expVal (φ u) w‖ ^ 2 / N u)) := by
        rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    _ ≤ (Finset.sum Finset.univ N) *
          Finset.sum Finset.univ (fun u : ι => C * N u) := by
        refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun u _ => hN_nonneg u)
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hu : N u = 0
        · simp [hu]
        · have hpos : 0 < N u := lt_of_le_of_ne (hN_nonneg u) (Ne.symm hu)
          simp only [hu, ite_false]
          rw [← Finset.sum_div, div_le_iff₀ hpos]
          have hb := hbound u
          linarith [sq (N u)]
    _ = C * (Finset.sum Finset.univ N) ^ 2 := by
        rw [← Finset.mul_sum]; ring

private lemma five_qubit_s1_le_five (ψ : (Fin 5 → Fin 2) → ℂ)
    (hnorm : Finset.sum Finset.univ (fun x => ‖ψ x‖ ^ 2) = 1) :
    sectorLengthN ψ 1 ≤ 5 := by
  have hsingle : ∀ i : Fin 5,
      Finset.sum (Finset.univ.filter fun a : Fin 4 => a ≠ 0) (fun a =>
        ‖expVal ψ (fun j => if j = i then a else 0)‖ ^ 2) ≤ 1 := by
    intro i
    let ι := {j : Fin 5 // j ≠ i} → Fin 2
    let merge : ι → (Fin 1 → Fin 2) → (Fin 5 → Fin 2) := fun u b j =>
      if h : j = i then b 0 else u ⟨j, h⟩
    let φ : ι → (Fin 1 → Fin 2) → ℂ := fun u b => ψ (merge u b)
    let W : Finset (Fin 1 → Fin 4) := Finset.univ.filter fun w : Fin 1 → Fin 4 =>
      (Finset.univ.filter fun k : Fin 1 => w k ≠ 0).card = 1
    let hmerge_equiv : (ι × (Fin 1 → Fin 2)) ≃ (Fin 5 → Fin 2) :=
      ⟨fun p => merge p.1 p.2,
       fun x => (fun j => x j.val, fun _ => x i),
       fun ⟨u, b⟩ => by
         ext j
         · simp [merge, j.property]
         · fin_cases j; simp [merge],
       fun x => by
         ext j; by_cases h : j = i <;> simp [merge, h]⟩
    have hexp : ∀ w : Fin 1 → Fin 4,
        expVal ψ (fun j => if j = i then w 0 else 0) =
        Finset.sum Finset.univ (fun u : ι => expVal (φ u) w) := by
      intro w
      unfold expVal
      rw [← hmerge_equiv.sum_comp]
      conv_lhs =>
        arg 2; ext p
        rw [← hmerge_equiv.sum_comp]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · refine Finset.sum_congr rfl fun b₂ _ => ?_
        have hprod : Finset.prod Finset.univ (fun j : Fin 5 =>
            pauliEntry (if j = i then w 0 else 0) (merge u b₁ j) (merge u b₂ j)) =
            Finset.prod Finset.univ (fun k : Fin 1 => pauliEntry (w k) (b₁ k) (b₂ k)) := by
          rw [Fin.prod_univ_one]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
          have hrest : Finset.prod (Finset.univ.erase i) (fun j : Fin 5 =>
              pauliEntry (if j = i then w 0 else 0) (merge u b₁ j) (merge u b₂ j)) = 1 := by
            refine Finset.prod_eq_one fun j hj => ?_
            have hne : j ≠ i := (Finset.mem_erase.mp hj).1
            simp [hne, merge, pauliEntry]
          rw [hrest, mul_one]
          simp [merge]
        simp only [hmerge_equiv, Equiv.coe_fn_mk, φ, hprod]
      · intro u' _ hu'
        refine Finset.sum_eq_zero fun b₂ _ => ?_
        have hex : ∃ j : {j : Fin 5 // j ≠ i}, u j ≠ u' j := by
          by_contra hall; push Not at hall; exact hu' (funext fun j => (hall j).symm)
        rcases hex with ⟨⟨j, hj⟩, hne⟩
        have hprod : Finset.prod Finset.univ (fun k : Fin 5 =>
            pauliEntry (if k = i then w 0 else 0) (merge u b₁ k) (merge u' b₂ k)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, merge, pauliEntry, hne])
        simp only [hmerge_equiv, Equiv.coe_fn_mk, hprod, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcs := cauchy_schwarz_slice φ W 1 (fun u => by
      have := sectorLengthN_one_qubit (φ u)
      unfold sectorLengthN at this
      linarith)
    have hnorm_split : Finset.sum Finset.univ (fun u : ι =>
        Finset.sum Finset.univ (fun b : Fin 1 → Fin 2 => ‖φ u b‖ ^ 2)) = 1 := by
      calc Finset.sum Finset.univ (fun u : ι =>
              Finset.sum Finset.univ (fun b : Fin 1 → Fin 2 => ‖φ u b‖ ^ 2))
          = Finset.sum Finset.univ (fun p : ι × (Fin 1 → Fin 2) => ‖ψ (hmerge_equiv p)‖ ^ 2) :=
            (Fintype.sum_prod_type (fun p : ι × (Fin 1 → Fin 2) => ‖ψ (hmerge_equiv p)‖ ^ 2)).symm
        _ = Finset.sum Finset.univ (fun x : Fin 5 → Fin 2 => ‖ψ x‖ ^ 2) :=
            hmerge_equiv.sum_comp (fun x => ‖ψ x‖ ^ 2)
        _ = 1 := hnorm
    rw [hnorm_split, one_pow, mul_one] at hcs
    have hW : Finset.sum (Finset.univ.filter fun a : Fin 4 => a ≠ 0) (fun a =>
        ‖expVal ψ (fun j => if j = i then a else 0)‖ ^ 2) =
        Finset.sum W (fun w => ‖Finset.sum Finset.univ (fun u : ι => expVal (φ u) w)‖ ^ 2) := by
      refine Finset.sum_bij (fun a _ => fun _ => a) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simp [W, ha]
      · intro a₁ _ a₂ _ h; exact congrFun h 0
      · intro w hw
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hw0 : w 0 ≠ 0 := by
          by_contra h0
          have : (Finset.univ.filter fun k : Fin 1 => w k ≠ 0) = ∅ := by
            ext k; fin_cases k; simp [h0]
          rw [this] at hw; simp at hw
        exact ⟨w 0, by simp [hw0], funext fun k => by fin_cases k; rfl⟩
      · intro a _; rw [← hexp (fun _ => a)]
    rw [hW]
    exact hcs
  have hsum : sectorLengthN ψ 1 =
      Finset.sum Finset.univ (fun i : Fin 5 =>
        Finset.sum (Finset.univ.filter fun a : Fin 4 => a ≠ 0) (fun a =>
          ‖expVal ψ (fun j => if j = i then a else 0)‖ ^ 2)) := by
    symm
    unfold sectorLengthN
    rw [Finset.sum_sigma' Finset.univ (fun _ : Fin 5 => Finset.univ.filter fun a : Fin 4 => a ≠ 0)
      (fun i a => ‖expVal ψ (fun j => if j = i then a else 0)‖ ^ 2)]
    refine Finset.sum_bij (fun p _ => fun j => if j = p.1 then p.2 else 0) ?_ ?_ ?_ ?_
    · intro ⟨i, a⟩ ha
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at ha ⊢
      have hf : (Finset.univ.filter fun j : Fin 5 => (if j = i then a else 0) ≠ 0) = {i} := by
        ext j; by_cases hj : j = i <;> simp [hj, ha]
      rw [hf, Finset.card_singleton]
    · intro ⟨i₁, a₁⟩ ha₁ ⟨i₂, a₂⟩ ha₂ h
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at ha₁ ha₂
      have hi : i₁ = i₂ := by
        by_contra hne
        have := congrFun h i₁
        simp [hne] at this
        exact ha₁ this
      subst hi
      have ha : a₁ = a₂ := by
        have := congrFun h i₁
        simpa using this
      subst ha
      rfl
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hw
      have hwi : w i ≠ 0 := by
        have hmem : i ∈ Finset.univ.filter fun j : Fin 5 => w j ≠ 0 := by rw [hi]; simp
        exact (Finset.mem_filter.mp hmem).2
      refine ⟨⟨i, w i⟩, by simp [hwi], ?_⟩
      funext j
      by_cases hj : j = i
      · simp [hj]
      · simp only [hj, ite_false]
        by_contra hne
        have hmem : j ∈ Finset.univ.filter fun k : Fin 5 => w k ≠ 0 := by simp [Ne.symm hne]
        rw [hi] at hmem
        exact hj (Finset.mem_singleton.mp hmem)
    · intro _ _; rfl
  rw [hsum]
  calc Finset.sum Finset.univ (fun i : Fin 5 =>
        Finset.sum (Finset.univ.filter fun a : Fin 4 => a ≠ 0) (fun a =>
          ‖expVal ψ (fun j => if j = i then a else 0)‖ ^ 2))
      ≤ Finset.sum Finset.univ (fun _ : Fin 5 => (1 : ℝ)) := Finset.sum_le_sum fun i _ => hsingle i
    _ = 5 := by simp

private lemma five_qubit_s2_le_ten (ψ : (Fin 5 → Fin 2) → ℂ)
    (hnorm : Finset.sum Finset.univ (fun x => ‖ψ x‖ ^ 2) = 1) :
    sectorLengthN ψ 2 ≤ 10 := by
  have htriple : ∀ (a b : Fin 5), a ≠ b →
      Finset.sum
        (Finset.univ.filter fun w : Fin 5 → Fin 4 =>
          (Finset.univ.filter fun i : Fin 5 => w i ≠ 0).card = 2 ∧ w a = 0 ∧ w b = 0)
        (fun w => ‖expVal ψ w‖ ^ 2) ≤ 3 := by
    intro a b hab
    let S : Finset (Fin 5) := Finset.univ \ {a, b}
    have hScard : S.card = 3 := by
      have hpair : ({a, b} : Finset (Fin 5)).card = 2 := Finset.card_pair hab
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hpair]
    let eS : Fin 3 ≃ {i : Fin 5 // i ∈ S} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
    let ι := Fin 2 × Fin 2
    let merge : ι → (Fin 3 → Fin 2) → (Fin 5 → Fin 2) := fun u c j =>
      if h : j ∈ S then c (eS.symm ⟨j, h⟩) else if j = a then u.1 else u.2
    let φ : ι → (Fin 3 → Fin 2) → ℂ := fun u c => ψ (merge u c)
    let W : Finset (Fin 3 → Fin 4) := Finset.univ.filter fun w : Fin 3 → Fin 4 =>
      (Finset.univ.filter fun k : Fin 3 => w k ≠ 0).card = 2
    let hmerge_equiv : (ι × (Fin 3 → Fin 2)) ≃ (Fin 5 → Fin 2) :=
      ⟨fun p => merge p.1 p.2,
       fun x => ((x a, x b), fun k => x (eS k).val),
       fun ⟨⟨u1, u2⟩, c⟩ => by
         have haS : a ∉ S := by simp [S]
         have hbS : b ∉ S := by simp [S]
         ext
         · simp [merge, haS]
         · simp [merge, hbS, hab.symm]
         · simp [merge, (eS _).property],
       fun x => by
         ext j
         by_cases hj : j ∈ S
         · simp [merge, hj]
         · have hjb : j = a ∨ j = b := by
             simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
               Finset.mem_singleton, not_not] at hj
             exact hj
           rcases hjb with rfl | rfl
           · simp [merge, hj]
           · simp [merge, hj, hab.symm]⟩
    let liftW : (Fin 3 → Fin 4) → (Fin 5 → Fin 4) := fun w j =>
      if h : j ∈ S then w (eS.symm ⟨j, h⟩) else 0
    have hexp : ∀ w : Fin 3 → Fin 4,
        expVal ψ (liftW w) = Finset.sum Finset.univ (fun u : ι => expVal (φ u) w) := by
      intro w
      unfold expVal
      rw [← hmerge_equiv.sum_comp]
      conv_lhs =>
        arg 2; ext p
        rw [← hmerge_equiv.sum_comp]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · refine Finset.sum_congr rfl fun c₂ _ => ?_
        have hprod : Finset.prod Finset.univ (fun j : Fin 5 =>
            pauliEntry (liftW w j) (merge u c₁ j) (merge u c₂ j)) =
            Finset.prod Finset.univ (fun k : Fin 3 => pauliEntry (w k) (c₁ k) (c₂ k)) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
          have hnotS : Finset.prod (Finset.univ.filter (· ∉ S)) (fun j : Fin 5 =>
              pauliEntry (liftW w j) (merge u c₁ j) (merge u c₂ j)) = 1 := by
            refine Finset.prod_eq_one fun j hj => ?_
            have hnj : j ∉ S := (Finset.mem_filter.mp hj).2
            simp [liftW, merge, hnj, pauliEntry]
          rw [hnotS, mul_one]
          refine Finset.prod_bij (fun j hj => eS.symm ⟨j, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j₁ hj₁ j₂ hj₂ h
            have h1 := congrArg (fun k => (eS k).val) h
            simpa using h1
          · intro k _
            exact ⟨(eS k).val, by simp [(eS k).property], by simp⟩
          · intro j hj
            have hjS : j ∈ S := (Finset.mem_filter.mp hj).2
            simp [liftW, merge, hjS]
        simp only [hmerge_equiv, Equiv.coe_fn_mk, φ, hprod]
      · intro u' _ hu'
        refine Finset.sum_eq_zero fun c₂ _ => ?_
        have haS : a ∉ S := by simp [S]
        have hbS : b ∉ S := by simp [S]
        have hdiff : u.1 ≠ u'.1 ∨ u.2 ≠ u'.2 := by
          by_contra h; push Not at h; exact hu' (Prod.ext h.1.symm h.2.symm)
        rcases hdiff with h1 | h2
        · have hprod : Finset.prod Finset.univ (fun j : Fin 5 =>
              pauliEntry (liftW w j) (merge u c₁ j) (merge u' c₂ j)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ a) (by simp [liftW, merge, haS, pauliEntry, h1])
          simp only [hmerge_equiv, Equiv.coe_fn_mk, hprod, mul_zero, zero_mul]
        · have hprod : Finset.prod Finset.univ (fun j : Fin 5 =>
              pauliEntry (liftW w j) (merge u c₁ j) (merge u' c₂ j)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ b)
              (by simp [liftW, merge, hbS, hab.symm, pauliEntry, h2])
          simp only [hmerge_equiv, Equiv.coe_fn_mk, hprod, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcs := cauchy_schwarz_slice φ W 3 (fun u => by
      have := sectorLengthN_three_qubit (φ u)
      unfold sectorLengthN at this
      linarith)
    have hnorm_split : Finset.sum Finset.univ (fun u : ι =>
        Finset.sum Finset.univ (fun c : Fin 3 → Fin 2 => ‖φ u c‖ ^ 2)) = 1 := by
      calc Finset.sum Finset.univ (fun u : ι =>
              Finset.sum Finset.univ (fun c : Fin 3 → Fin 2 => ‖φ u c‖ ^ 2))
          = Finset.sum Finset.univ (fun p : ι × (Fin 3 → Fin 2) => ‖ψ (hmerge_equiv p)‖ ^ 2) :=
            (Fintype.sum_prod_type (fun p : ι × (Fin 3 → Fin 2) => ‖ψ (hmerge_equiv p)‖ ^ 2)).symm
        _ = Finset.sum Finset.univ (fun x : Fin 5 → Fin 2 => ‖ψ x‖ ^ 2) :=
            hmerge_equiv.sum_comp (fun x => ‖ψ x‖ ^ 2)
        _ = 1 := hnorm
    rw [hnorm_split, one_pow, mul_one] at hcs
    have hW : Finset.sum
        (Finset.univ.filter fun w : Fin 5 → Fin 4 =>
          (Finset.univ.filter fun i : Fin 5 => w i ≠ 0).card = 2 ∧ w a = 0 ∧ w b = 0)
        (fun w => ‖expVal ψ w‖ ^ 2) =
        Finset.sum W (fun w => ‖Finset.sum Finset.univ (fun u : ι => expVal (φ u) w)‖ ^ 2) := by
      refine Finset.sum_bij (fun w _ => fun k => w (eS k).val) ?_ ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hw.1]
        refine Finset.card_bij (fun k _ => (eS k).val) ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
        · intro k₁ _ k₂ _ h; exact eS.injective (Subtype.ext h)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hjS : j ∈ S := by
            simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            rintro (rfl | rfl)
            · exact hj hw.2.1
            · exact hj hw.2.2
          exact ⟨eS.symm ⟨j, hjS⟩, by simp [hj], by simp⟩
      · intro w₁ hw₁ w₂ hw₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
        funext j
        by_cases hj : j ∈ S
        · have := congrFun h (eS.symm ⟨j, hj⟩)
          simpa using this
        · have hjb : j = a ∨ j = b := by
            simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, not_not] at hj
            exact hj
          rcases hjb with rfl | rfl
          · rw [hw₁.2.1, hw₂.2.1]
          · rw [hw₁.2.2, hw₂.2.2]
      · intro w hw
        simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        refine ⟨liftW w, ?_, funext fun k => by simp [liftW, (eS k).property]⟩
        have haS : a ∉ S := by simp [S]
        have hbS : b ∉ S := by simp [S]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, liftW, haS, hbS, dite_false,
          and_self, and_true]
        rw [← hw]
        refine Finset.card_bij (fun j hj => eS.symm ⟨j, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          by_contra hnj; simp [hnj] at hj⟩) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          split_ifs at hj with hjS
          · exact hj
          · exact absurd rfl hj
        · intro j₁ hj₁ j₂ hj₂ h
          have h1 := congrArg (fun k => (eS k).val) h
          simpa using h1
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨(eS k).val, by simp [(eS k).property, hk], by simp⟩
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hw_eq : liftW (fun k => w (eS k).val) = w := by
          funext j
          by_cases hj : j ∈ S
          · simp [liftW, hj]
          · have hjb : j = a ∨ j = b := by
              simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton, not_not] at hj
              exact hj
            rcases hjb with rfl | rfl
            · simp [liftW, hj, hw.2.1]
            · simp [liftW, hj, hw.2.2]
        rw [← hexp, hw_eq]
    rw [hW]
    exact hcs
  -- Sum over all 20 ordered pairs (a, b) with a ≠ b
  set pairs : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun p : Fin 5 × Fin 5 => p.1 ≠ p.2
  have hbound_pairs : Finset.sum pairs (fun p =>
      Finset.sum
        (Finset.univ.filter fun w : Fin 5 → Fin 4 =>
          (Finset.univ.filter fun i : Fin 5 => w i ≠ 0).card = 2 ∧ w p.1 = 0 ∧ w p.2 = 0)
        (fun w => ‖expVal ψ w‖ ^ 2)) ≤ 60 := by
    calc Finset.sum pairs (fun p =>
          Finset.sum
            (Finset.univ.filter fun w : Fin 5 → Fin 4 =>
              (Finset.univ.filter fun i : Fin 5 => w i ≠ 0).card = 2 ∧ w p.1 = 0 ∧ w p.2 = 0)
            (fun w => ‖expVal ψ w‖ ^ 2))
        ≤ Finset.sum pairs (fun _ => (3 : ℝ)) :=
          Finset.sum_le_sum fun p hp => htriple p.1 p.2 (Finset.mem_filter.mp hp).2
      _ = 60 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : pairs.card = 20 := by decide
          rw [hcard]; norm_num
  have hdouble : Finset.sum pairs (fun p =>
      Finset.sum
        (Finset.univ.filter fun w : Fin 5 → Fin 4 =>
          (Finset.univ.filter fun i : Fin 5 => w i ≠ 0).card = 2 ∧ w p.1 = 0 ∧ w p.2 = 0)
        (fun w => ‖expVal ψ w‖ ^ 2)) = 6 * sectorLengthN ψ 2 := by
    unfold sectorLengthN
    rw [Finset.mul_sum]
    have hrewrite : ∀ p : Fin 5 × Fin 5,
        Finset.sum
          (Finset.univ.filter fun w : Fin 5 → Fin 4 =>
            (Finset.univ.filter fun i : Fin 5 => w i ≠ 0).card = 2 ∧ w p.1 = 0 ∧ w p.2 = 0)
          (fun w => ‖expVal ψ w‖ ^ 2) =
        Finset.sum
          (Finset.univ.filter fun w : Fin 5 → Fin 4 =>
            (Finset.univ.filter fun i : Fin 5 => w i ≠ 0).card = 2)
          (fun w => if w p.1 = 0 ∧ w p.2 = 0 then ‖expVal ψ w‖ ^ 2 else 0) := by
      intro p
      rw [← Finset.sum_filter, Finset.filter_filter]
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    set Z : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 => w i = 0
    have hZcard : Z.card = 3 := by
      have htot : (Finset.univ.filter fun i : Fin 5 => w i ≠ 0).card + Z.card = 5 := by
        rw [← Finset.card_union_of_disjoint]
        · have : (Finset.univ.filter fun i : Fin 5 => w i ≠ 0) ∪ Z = Finset.univ := by
            ext i; simp only [Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              iff_true]; exact ne_or_eq _ _
          rw [this, Finset.card_univ, Fintype.card_fin]
        · rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact h1 h2
      omega
    have hpf : (pairs.filter fun p => w p.1 = 0 ∧ w p.2 = 0) =
        (Z ×ˢ Z).filter fun p => p.1 ≠ p.2 := by
      ext ⟨a, b⟩
      simp only [pairs, Z, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      tauto
    have hcard6 : (pairs.filter fun p => w p.1 = 0 ∧ w p.2 = 0).card = 6 := by
      rw [hpf]
      have hdiag : ((Z ×ˢ Z).filter fun p => p.1 = p.2).card = Z.card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp; exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
        · intro p₁ hp₁ p₂ hp₂ h
          have e1 : p₁.1 = p₁.2 := (Finset.mem_filter.mp hp₁).2
          have e2 : p₂.1 = p₂.2 := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext h (e1.symm.trans (h.trans e2))
        · intro z hz; exact ⟨(z, z), by simp [hz], rfl⟩
      have hsum2 : ((Z ×ˢ Z).filter fun p => p.1 ≠ p.2).card +
          ((Z ×ˢ Z).filter fun p => p.1 = p.2).card = (Z ×ˢ Z).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        · rw [Finset.disjoint_left]; intro p h1 h2
          exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [Finset.card_product, hZcard] at hsum2
      rw [hZcard] at hdiag
      omega
    rw [hcard6]
    norm_num
  linarith


private lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private def bitsToNat (x : Fin 5 → Fin 2) : ℕ :=
  16 * (x 0).val + 8 * (x 1).val + 4 * (x 2).val + 2 * (x 3).val + (x 4).val

private def plusL (x : Fin 5 → Fin 2) : ℤ :=
  match bitsToNat x with
  | 0 | 5 | 9 | 10 | 11 | 13 | 18 | 20 | 21 | 22 | 26 | 31 => 1
  | _ => -1

private def ghz5 (x : Fin 5 → Fin 2) : ℤ :=
  if (∀ i : Fin 5, x i = 0) ∨ (∀ i : Fin 5, x i = 1) then 1 else 0

private def wt5 (x : Fin 5 → Fin 2) : ℕ :=
  (x 0).val + (x 1).val + (x 2).val + (x 3).val + (x 4).val

private lemma wt5_le_five (x : Fin 5 → Fin 2) : wt5 x ≤ 5 := by
  revert x; decide

private def flip5 (q : Fin 5) (x : Fin 5 → Fin 2) : Fin 5 → Fin 2 :=
  fun j => if j = q then 1 - x j else x j

private lemma wt5_add_flip5_lt (q : Fin 5) (x : Fin 5 → Fin 2) :
    wt5 x + wt5 (flip5 q x) < 10 := by
  revert q x; decide

private noncomputable def psiRaw (t r : ℝ) (x : Fin 5 → Fin 2) : ℂ :=
  ⟨Real.sqrt (1 - t) * (plusL x : ℝ) * r ^ wt5 x,
   Real.sqrt t * (ghz5 x : ℝ) * r ^ wt5 x⟩

private def normSqRaw (t r : ℝ) : ℝ :=
  (1 - t) * (1 + r ^ 2) ^ 5 + t * (1 + r ^ 10)

private lemma normSqRaw_ge_one {t r : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 ≤ normSqRaw t r := by
  unfold normSqRaw
  have h1 : 1 ≤ (1 + r ^ 2) ^ 5 := one_le_pow₀ (by nlinarith [sq_nonneg r])
  have h2 : 1 ≤ 1 + r ^ 10 := by
    have : 0 ≤ r ^ 10 := by positivity
    linarith
  nlinarith

private lemma sum_by_wt5 (f : (Fin 5 → Fin 2) → ℤ) (u : ℝ) :
    Finset.sum Finset.univ (fun x : Fin 5 → Fin 2 => (f x : ℝ) * u ^ wt5 x) =
    Finset.sum (Finset.range 6) (fun k =>
      ((Finset.sum (Finset.univ.filter fun x : Fin 5 → Fin 2 => wt5 x = k) f : ℤ) : ℝ) * u ^ k) := by
  have hpart : (Finset.univ : Finset (Fin 5 → Fin 2)) =
      (Finset.range 6).biUnion (fun k => Finset.univ.filter fun x : Fin 5 → Fin 2 => wt5 x = k) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and, true_iff]
    exact ⟨wt5 x, Nat.lt_succ_of_le (wt5_le_five x), rfl⟩
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [hx]
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)

private lemma sum_by_wt5_flip (q : Fin 5) (f : (Fin 5 → Fin 2) → ℤ) (r : ℝ) :
    Finset.sum Finset.univ (fun x : Fin 5 → Fin 2 => (f x : ℝ) * r ^ (wt5 x + wt5 (flip5 q x))) =
    Finset.sum (Finset.range 10) (fun k =>
      ((Finset.sum (Finset.univ.filter fun x : Fin 5 → Fin 2 =>
        wt5 x + wt5 (flip5 q x) = k) f : ℤ) : ℝ) * r ^ k) := by
  have hpart : (Finset.univ : Finset (Fin 5 → Fin 2)) =
      (Finset.range 10).biUnion (fun k =>
        Finset.univ.filter fun x : Fin 5 → Fin 2 => wt5 x + wt5 (flip5 q x) = k) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and, true_iff]
    exact ⟨wt5 x + wt5 (flip5 q x), wt5_add_flip5_lt q x, rfl⟩
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [hx]
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)

private lemma sum_norm_sq_psiRaw {t r : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Finset.sum Finset.univ (fun x : Fin 5 → Fin 2 => ‖psiRaw t r x‖ ^ 2) = normSqRaw t r := by
  have hterm : ∀ x : Fin 5 → Fin 2,
      ‖psiRaw t r x‖ ^ 2 =
      (1 - t) * (((plusL x) ^ 2 : ℤ) : ℝ) * (r ^ 2) ^ wt5 x +
      t * (((ghz5 x) ^ 2 : ℤ) : ℝ) * (r ^ 2) ^ wt5 x := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [psiRaw, Int.cast_pow]
    have hp : (r ^ wt5 x) ^ 2 = (r ^ 2) ^ wt5 x := by rw [← pow_mul, ← pow_mul, mul_comm]
    calc Real.sqrt (1 - t) * (plusL x : ℝ) * r ^ wt5 x *
          (Real.sqrt (1 - t) * (plusL x : ℝ) * r ^ wt5 x) +
          Real.sqrt t * (ghz5 x : ℝ) * r ^ wt5 x *
          (Real.sqrt t * (ghz5 x : ℝ) * r ^ wt5 x)
        = (Real.sqrt (1 - t)) ^ 2 * (plusL x : ℝ) ^ 2 * (r ^ wt5 x) ^ 2 +
          (Real.sqrt t) ^ 2 * (ghz5 x : ℝ) ^ 2 * (r ^ wt5 x) ^ 2 := by ring
      _ = (1 - t) * (plusL x : ℝ) ^ 2 * (r ^ 2) ^ wt5 x +
          t * (ghz5 x : ℝ) ^ 2 * (r ^ 2) ^ wt5 x := by
          rw [Real.sq_sqrt (sub_nonneg.mpr ht1), Real.sq_sqrt ht0, hp]
  simp_rw [hterm, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [sum_by_wt5 (fun x => (plusL x) ^ 2) (r ^ 2), sum_by_wt5 (fun x => (ghz5 x) ^ 2) (r ^ 2)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hp0 : (Finset.sum (Finset.univ.filter fun x : Fin 5 → Fin 2 => wt5 x = 0)
      (fun x => (plusL x) ^ 2)) = 1 := by decide
  have hp1 : (Finset.sum (Finset.univ.filter fun x : Fin 5 → Fin 2 => wt5 x = 1)
      (fun x => (plusL x) ^ 2)) = 5 := by decide
  have hp2 : (Finset.sum (Finset.univ.filter fun x : Fin 5 → Fin 2 => wt5 x = 2)
      (fun x => (plusL x) ^ 2)) = 10 := by decide
  have hp3 : (Finset.sum (Finset.univ.filter fun x : Fin 5 → Fin 2 => wt5 x = 3)
      (fun x => (plusL x) ^ 2)) = 10 := by decide
  have hp4 : (Finset.sum (Finset.univ.filter fun x : Fin 5 → Fin 2 => wt5 x = 4)
      (fun x => (plusL x) ^ 2)) = 5 := by decide
  have hp5 : (Finset.sum (Finset.univ.filter fun x : Fin 5 → Fin 2 => wt5 x = 5)
      (fun x => (plusL x) ^ 2)) = 1 := by decide
  have hg0 : (Finset.sum (Finset.univ.filter fun x : Fin 5 → Fin 2 => wt5 x = 0)
      (fun x => (ghz5 x) ^ 2)) = 1 := by decide
  have hg1 : (Finset.sum (Finset.univ.filter fun x : Fin 5 → Fin 2 => wt5 x = 1)
      (fun x => (ghz5 x) ^ 2)) = 0 := by decide
  have hg2 : (Finset.sum (Finset.univ.filter fun x : Fin 5 → Fin 2 => wt5 x = 2)
      (fun x => (ghz5 x) ^ 2)) = 0 := by decide
  have hg3 : (Finset.sum (Finset.univ.filter fun x : Fin 5 → Fin 2 => wt5 x = 3)
      (fun x => (ghz5 x) ^ 2)) = 0 := by decide
  have hg4 : (Finset.sum (Finset.univ.filter fun x : Fin 5 → Fin 2 => wt5 x = 4)
      (fun x => (ghz5 x) ^ 2)) = 0 := by decide
  have hg5 : (Finset.sum (Finset.univ.filter fun x : Fin 5 → Fin 2 => wt5 x = 5)
      (fun x => (ghz5 x) ^ 2)) = 1 := by decide
  rw [hp0, hp1, hp2, hp3, hp4, hp5, hg0, hg1, hg2, hg3, hg4, hg5]
  unfold normSqRaw
  push_cast
  ring

private noncomputable def psiNorm (t r : ℝ) (x : Fin 5 → Fin 2) : ℂ :=
  psiRaw t r x / (Real.sqrt (normSqRaw t r) : ℂ)

private lemma psiNorm_unit {t r : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Finset.sum Finset.univ (fun x : Fin 5 → Fin 2 => ‖psiNorm t r x‖ ^ 2) = 1 := by
  have hpos : 0 < normSqRaw t r := lt_of_lt_of_le zero_lt_one (normSqRaw_ge_one ht0 ht1)
  have hterm : ∀ x, ‖psiNorm t r x‖ ^ 2 = ‖psiRaw t r x‖ ^ 2 / normSqRaw t r := by
    intro x
    unfold psiNorm
    rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (le_of_lt hpos)]
  simp_rw [hterm, ← Finset.sum_div, sum_norm_sq_psiRaw ht0 ht1]
  exact div_self (ne_of_gt hpos)

private lemma expVal_psiNorm {t r : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (w : Fin 5 → Fin 4) :
    expVal (psiNorm t r) w = expVal (psiRaw t r) w / (normSqRaw t r : ℂ) := by
  have hpos : 0 < normSqRaw t r := lt_of_lt_of_le zero_lt_one (normSqRaw_ge_one ht0 ht1)
  unfold expVal psiNorm
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hstar : star ((Real.sqrt (normSqRaw t r) : ℝ) : ℂ) = (Real.sqrt (normSqRaw t r) : ℂ) :=
    Complex.conj_ofReal _
  have hmul : (Real.sqrt (normSqRaw t r) : ℂ) * (Real.sqrt (normSqRaw t r) : ℂ) =
      (normSqRaw t r : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hpos)]
  rw [star_div₀, hstar]
  have hne : (Real.sqrt (normSqRaw t r) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos))
  rw [← hmul]
  field_simp [hne]

private lemma sectorLengthN_psiNorm {t r : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (m : ℕ) :
    sectorLengthN (psiNorm t r) m = sectorLengthN (psiRaw t r) m / (normSqRaw t r) ^ 2 := by
  have hpos : 0 < normSqRaw t r := lt_of_lt_of_le zero_lt_one (normSqRaw_ge_one ht0 ht1)
  unfold sectorLengthN
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [expVal_psiNorm ht0 ht1, norm_div, div_pow, Complex.norm_real,
    Real.norm_of_nonneg (le_of_lt hpos)]

private lemma expVal_single_eq (ψ : (Fin 5 → Fin 2) → ℂ) (q : Fin 5) (a : Fin 4) :
    expVal ψ (fun j => if j = q then a else 0) =
    Finset.sum Finset.univ (fun x : Fin 5 → Fin 2 =>
      star (ψ x) * pauliEntry a (x q) (x q) * ψ x +
      star (ψ x) * pauliEntry a (x q) (1 - x q) * ψ (flip5 q x)) := by
  unfold expVal
  refine Finset.sum_congr rfl fun x _ => ?_
  have hne : x ≠ flip5 q x := by
    intro h
    have := congrFun h q
    simp only [flip5, ite_true] at this
    rcases fin2_cases (x q) with hq | hq <;> simp [hq] at this
  have hzero : ∀ y : Fin 5 → Fin 2, y ≠ x → y ≠ flip5 q x →
      star (ψ x) * (Finset.prod Finset.univ fun i : Fin 5 =>
        pauliEntry (if i = q then a else 0) (x i) (y i)) * ψ y = 0 := by
    intro y hyx hyf
    have hex : ∃ j : Fin 5, j ≠ q ∧ x j ≠ y j := by
      by_contra hall
      push Not at hall
      by_cases hq : y q = x q
      · apply hyx; funext j
        by_cases hj : j = q
        · subst hj; exact hq
        · exact (hall j hj).symm
      · apply hyf; funext j
        by_cases hj : j = q
        · subst hj
          simp only [flip5, ite_true]
          rcases fin2_cases (x j) with h0 | h1 <;>
            rcases fin2_cases (y j) with hy0 | hy1 <;>
            simp_all
        · simp only [flip5, hj, ite_false]
          exact (hall j hj).symm
    rcases hex with ⟨j, hjq, hxy⟩
    have hprod : Finset.prod Finset.univ (fun i : Fin 5 =>
        pauliEntry (if i = q then a else 0) (x i) (y i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hjq, pauliEntry, hxy])
    rw [hprod, mul_zero, zero_mul]
  have hpair : Finset.sum Finset.univ (fun y : Fin 5 → Fin 2 =>
      star (ψ x) * (Finset.prod Finset.univ fun i : Fin 5 =>
        pauliEntry (if i = q then a else 0) (x i) (y i)) * ψ y) =
      star (ψ x) * (Finset.prod Finset.univ fun i : Fin 5 =>
        pauliEntry (if i = q then a else 0) (x i) (x i)) * ψ x +
      star (ψ x) * (Finset.prod Finset.univ fun i : Fin 5 =>
        pauliEntry (if i = q then a else 0) (x i) (flip5 q x i)) * ψ (flip5 q x) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({x, flip5 q x} : Finset (Fin 5 → Fin 2)))]
    · rw [Finset.sum_pair hne]
    · intro y _ hy
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      exact hzero y hy.1 hy.2
  rw [hpair]
  have hp1 : Finset.prod Finset.univ (fun i : Fin 5 =>
      pauliEntry (if i = q then a else 0) (x i) (x i)) = pauliEntry a (x q) (x q) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
    have hrest : Finset.prod (Finset.univ.erase q) (fun i : Fin 5 =>
        pauliEntry (if i = q then a else 0) (x i) (x i)) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [(Finset.mem_erase.mp hi).1, pauliEntry]
    rw [hrest, mul_one]; simp
  have hp2 : Finset.prod Finset.univ (fun i : Fin 5 =>
      pauliEntry (if i = q then a else 0) (x i) (flip5 q x i)) = pauliEntry a (x q) (1 - x q) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ q)]
    have hrest : Finset.prod (Finset.univ.erase q) (fun i : Fin 5 =>
        pauliEntry (if i = q then a else 0) (x i) (flip5 q x i)) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [(Finset.mem_erase.mp hi).1, flip5, pauliEntry]
    rw [hrest, mul_one]; simp [flip5]
  rw [hp1, hp2]

private lemma expVal_eq_re_of_star (z : ℂ) (hz : star z = z) : ‖z‖ ^ 2 = z.re ^ 2 := by
  have him : z.im = 0 := by
    have := congrArg Complex.im hz
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]
  ring

private lemma coeff_X_all (q : Fin 5) (k : Fin 10) :
    Finset.sum (Finset.univ.filter fun x : Fin 5 → Fin 2 => wt5 x + wt5 (flip5 q x) = k.val)
      (fun x => plusL x * plusL (flip5 q x)) =
    match k.val with | 1 => -2 | 5 => 4 | 9 => -2 | _ => 0 := by
  revert q k; decide

private lemma coeff_Y_all (q : Fin 5) (k : Fin 10) :
    Finset.sum (Finset.univ.filter fun x : Fin 5 → Fin 2 => wt5 x + wt5 (flip5 q x) = k.val)
      (fun x => (if x q = 0 then (1 : ℤ) else -1) *
        (plusL x * ghz5 (flip5 q x) - ghz5 x * plusL (flip5 q x))) =
    match k.val with | 1 => 2 | 9 => -2 | _ => 0 := by
  revert q k; decide

private lemma coeff_Zp_all (q : Fin 5) (k : Fin 6) :
    Finset.sum (Finset.univ.filter fun x : Fin 5 → Fin 2 => wt5 x = k.val)
      (fun x => (if x q = 0 then (1 : ℤ) else -1) * (plusL x) ^ 2) =
    match k.val with | 0 => 1 | 1 => 3 | 2 => 2 | 3 => -2 | 4 => -3 | 5 => -1 | _ => 0 := by
  revert q k; decide

private lemma coeff_Zg_all (q : Fin 5) (k : Fin 6) :
    Finset.sum (Finset.univ.filter fun x : Fin 5 → Fin 2 => wt5 x = k.val)
      (fun x => (if x q = 0 then (1 : ℤ) else -1) * (ghz5 x) ^ 2) =
    match k.val with | 0 => 1 | 5 => -1 | _ => 0 := by
  revert q k; decide

private lemma ghz5_flip_zero (q : Fin 5) (x : Fin 5 → Fin 2) : ghz5 x * ghz5 (flip5 q x) = 0 := by
  revert q x; decide

private lemma psiRaw_single_X {t r : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (q : Fin 5) :
    (expVal (psiRaw t r) (fun j => if j = q then 1 else 0)).re =
    -2 * (1 - t) * r * (1 - r ^ 4) ^ 2 := by
  rw [expVal_single_eq, Complex.re_sum]
  have hterm : ∀ x : Fin 5 → Fin 2,
      (star (psiRaw t r x) * pauliEntry 1 (x q) (x q) * psiRaw t r x +
        star (psiRaw t r x) * pauliEntry 1 (x q) (1 - x q) * psiRaw t r (flip5 q x)).re =
      (1 - t) * (((plusL x * plusL (flip5 q x) : ℤ) : ℝ) * r ^ (wt5 x + wt5 (flip5 q x))) +
      t * (((ghz5 x * ghz5 (flip5 q x) : ℤ) : ℝ) * r ^ (wt5 x + wt5 (flip5 q x))) := by
    intro x
    have hp0 : pauliEntry 1 (x q) (x q) = 0 := by simp [pauliEntry]
    have hp1 : pauliEntry 1 (x q) (1 - x q) = 1 := by
      rcases fin2_cases (x q) with h | h <;> simp [pauliEntry, h]
    rw [hp0, hp1, mul_zero, zero_mul, zero_add, mul_one]
    simp only [psiRaw, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Int.cast_mul]
    rw [pow_add]
    have hs1 : Real.sqrt (1 - t) * Real.sqrt (1 - t) = 1 - t :=
      Real.mul_self_sqrt (sub_nonneg.mpr ht1)
    have hs2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0
    calc Real.sqrt (1 - t) * (plusL x : ℝ) * r ^ wt5 x *
          (Real.sqrt (1 - t) * (plusL (flip5 q x) : ℝ) * r ^ wt5 (flip5 q x)) -
          -(Real.sqrt t * (ghz5 x : ℝ) * r ^ wt5 x) *
          (Real.sqrt t * (ghz5 (flip5 q x) : ℝ) * r ^ wt5 (flip5 q x))
        = (Real.sqrt (1 - t) * Real.sqrt (1 - t)) *
          ((plusL x : ℝ) * (plusL (flip5 q x) : ℝ) * (r ^ wt5 x * r ^ wt5 (flip5 q x))) +
          (Real.sqrt t * Real.sqrt t) *
          ((ghz5 x : ℝ) * (ghz5 (flip5 q x) : ℝ) * (r ^ wt5 x * r ^ wt5 (flip5 q x))) := by ring
      _ = _ := by rw [hs1, hs2]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_by_wt5_flip q (fun x => plusL x * plusL (flip5 q x)) r,
      sum_by_wt5_flip q (fun x => ghz5 x * ghz5 (flip5 q x)) r]
  have hcx : Finset.sum (Finset.range 10) (fun k =>
      ((Finset.sum (Finset.univ.filter fun x : Fin 5 → Fin 2 =>
        wt5 x + wt5 (flip5 q x) = k) (fun x => plusL x * plusL (flip5 q x)) : ℤ) : ℝ) * r ^ k) =
      -2 * r + 4 * r ^ 5 - 2 * r ^ 9 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [coeff_X_all q]
    simp [Fin.sum_univ_succ]
    ring
  have hgz : Finset.sum (Finset.range 10) (fun k =>
      ((Finset.sum (Finset.univ.filter fun x : Fin 5 → Fin 2 =>
        wt5 x + wt5 (flip5 q x) = k) (fun x => ghz5 x * ghz5 (flip5 q x)) : ℤ) : ℝ) * r ^ k) = 0 := by
    exact Finset.sum_eq_zero fun k _ => by rw [Finset.sum_eq_zero fun x _ => ghz5_flip_zero q x]; simp
  rw [hcx, hgz]; ring

private lemma psiRaw_single_Y (t r : ℝ) (q : Fin 5) :
    (expVal (psiRaw t r) (fun j => if j = q then 2 else 0)).re =
    2 * Real.sqrt (1 - t) * Real.sqrt t * r * (1 - r ^ 8) := by
  rw [expVal_single_eq, Complex.re_sum]
  let fY : (Fin 5 → Fin 2) → ℤ := fun x =>
    (if x q = 0 then 1 else -1) * (plusL x * ghz5 (flip5 q x) - ghz5 x * plusL (flip5 q x))
  have hterm : ∀ x : Fin 5 → Fin 2,
      (star (psiRaw t r x) * pauliEntry 2 (x q) (x q) * psiRaw t r x +
        star (psiRaw t r x) * pauliEntry 2 (x q) (1 - x q) * psiRaw t r (flip5 q x)).re =
      Real.sqrt (1 - t) * Real.sqrt t * ((fY x : ℝ) * r ^ (wt5 x + wt5 (flip5 q x))) := by
    intro x
    have hp0 : pauliEntry 2 (x q) (x q) = 0 := by simp [pauliEntry]
    rw [hp0, mul_zero, zero_mul, zero_add]
    rcases fin2_cases (x q) with h | h
    · have hp1 : pauliEntry 2 (x q) (1 - x q) = -Complex.I := by simp [pauliEntry, h]
      rw [hp1]
      simp only [psiRaw, fY, h, ite_true, Complex.star_def, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im, Int.cast_mul, Int.cast_sub, Int.cast_one]
      rw [pow_add]; ring
    · have hp1 : pauliEntry 2 (x q) (1 - x q) = Complex.I := by simp [pauliEntry, h]
      rw [hp1]
      simp only [psiRaw, fY, h, one_ne_zero, ite_false, Complex.star_def, Complex.mul_re,
        Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
        Int.cast_mul, Int.cast_sub, Int.cast_neg, Int.cast_one]
      rw [pow_add]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_by_wt5_flip q fY r]
  have hcy : Finset.sum (Finset.range 10) (fun k =>
      ((Finset.sum (Finset.univ.filter fun x : Fin 5 → Fin 2 =>
        wt5 x + wt5 (flip5 q x) = k) fY : ℤ) : ℝ) * r ^ k) =
      2 * r - 2 * r ^ 9 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [fY, coeff_Y_all q]
    simp [Fin.sum_univ_succ]
    ring
  rw [hcy]; ring

private lemma psiRaw_single_Z {t r : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (q : Fin 5) :
    (expVal (psiRaw t r) (fun j => if j = q then 3 else 0)).re =
    (1 - t) * (1 - r ^ 2) * (1 + r ^ 2) ^ 4 + t * (1 - r ^ 10) := by
  rw [expVal_single_eq, Complex.re_sum]
  have hterm : ∀ x : Fin 5 → Fin 2,
      (star (psiRaw t r x) * pauliEntry 3 (x q) (x q) * psiRaw t r x +
        star (psiRaw t r x) * pauliEntry 3 (x q) (1 - x q) * psiRaw t r (flip5 q x)).re =
      (1 - t) * ((((if x q = 0 then (1 : ℤ) else -1) * (plusL x) ^ 2 : ℤ) : ℝ) * (r ^ 2) ^ wt5 x) +
      t * ((((if x q = 0 then (1 : ℤ) else -1) * (ghz5 x) ^ 2 : ℤ) : ℝ) * (r ^ 2) ^ wt5 x) := by
    intro x
    have hp1 : pauliEntry 3 (x q) (1 - x q) = 0 := by
      rcases fin2_cases (x q) with h | h <;> simp [pauliEntry, h]
    rw [hp1, mul_zero, zero_mul, add_zero]
    have hp : (r ^ wt5 x) ^ 2 = (r ^ 2) ^ wt5 x := by rw [← pow_mul, ← pow_mul, mul_comm]
    have hs1 : Real.sqrt (1 - t) * Real.sqrt (1 - t) = 1 - t :=
      Real.mul_self_sqrt (sub_nonneg.mpr ht1)
    have hs2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0
    have hsq : r ^ wt5 x * r ^ wt5 x = (r ^ 2) ^ wt5 x := by rw [← sq, hp]
    rcases fin2_cases (x q) with h | h
    · have hp0 : pauliEntry 3 (x q) (x q) = 1 := by simp [pauliEntry, h]
      rw [hp0, mul_one]
      simp only [psiRaw, h, ite_true, Complex.star_def, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Int.cast_mul, Int.cast_pow, Int.cast_one]
      calc Real.sqrt (1 - t) * (plusL x : ℝ) * r ^ wt5 x *
            (Real.sqrt (1 - t) * (plusL x : ℝ) * r ^ wt5 x) -
            -(Real.sqrt t * (ghz5 x : ℝ) * r ^ wt5 x) *
            (Real.sqrt t * (ghz5 x : ℝ) * r ^ wt5 x)
          = (Real.sqrt (1 - t) * Real.sqrt (1 - t)) *
            (1 * (plusL x : ℝ) ^ 2 * (r ^ wt5 x * r ^ wt5 x)) +
            (Real.sqrt t * Real.sqrt t) *
            (1 * (ghz5 x : ℝ) ^ 2 * (r ^ wt5 x * r ^ wt5 x)) := by ring
        _ = _ := by rw [hs1, hs2, hsq]
    · have hp0 : pauliEntry 3 (x q) (x q) = -1 := by simp [pauliEntry, h]
      rw [hp0]
      have hneg : star (psiRaw t r x) * (-1 : ℂ) * psiRaw t r x = -(star (psiRaw t r x) * psiRaw t r x) := by
        ring
      rw [hneg, Complex.neg_re]
      simp only [psiRaw, h, one_ne_zero, ite_false, Complex.star_def, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      calc -(Real.sqrt (1 - t) * (plusL x : ℝ) * r ^ wt5 x *
              (Real.sqrt (1 - t) * (plusL x : ℝ) * r ^ wt5 x) -
              -(Real.sqrt t * (ghz5 x : ℝ) * r ^ wt5 x) *
              (Real.sqrt t * (ghz5 x : ℝ) * r ^ wt5 x))
          = (Real.sqrt (1 - t) * Real.sqrt (1 - t)) *
            (-1 * (plusL x : ℝ) ^ 2 * (r ^ wt5 x * r ^ wt5 x)) +
            (Real.sqrt t * Real.sqrt t) *
            (-1 * (ghz5 x : ℝ) ^ 2 * (r ^ wt5 x * r ^ wt5 x)) := by ring
        _ = _ := by rw [hs1, hs2, hsq]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_by_wt5 (fun x => (if x q = 0 then (1 : ℤ) else -1) * (plusL x) ^ 2) (r ^ 2),
      sum_by_wt5 (fun x => (if x q = 0 then (1 : ℤ) else -1) * (ghz5 x) ^ 2) (r ^ 2)]
  have hczp : Finset.sum (Finset.range 6) (fun k =>
      ((Finset.sum (Finset.univ.filter fun x : Fin 5 → Fin 2 => wt5 x = k)
        (fun x => (if x q = 0 then (1 : ℤ) else -1) * (plusL x) ^ 2) : ℤ) : ℝ) * (r ^ 2) ^ k) =
      (1 - r ^ 2) * (1 + r ^ 2) ^ 4 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [coeff_Zp_all q]
    simp [Fin.sum_univ_succ]
    ring
  have hczg : Finset.sum (Finset.range 6) (fun k =>
      ((Finset.sum (Finset.univ.filter fun x : Fin 5 → Fin 2 => wt5 x = k)
        (fun x => (if x q = 0 then (1 : ℤ) else -1) * (ghz5 x) ^ 2) : ℤ) : ℝ) * (r ^ 2) ^ k) =
      1 - r ^ 10 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [coeff_Zg_all q]
    simp [Fin.sum_univ_succ]
    ring
  rw [hczp, hczg]; ring

private def s1Num (t u : ℝ) : ℝ :=
  5 * (1 - u) ^ 2 *
    ((1 - t) ^ 2 * (u ^ 8 + 12 * u ^ 7 + 36 * u ^ 6 + 52 * u ^ 5 + 54 * u ^ 4 +
        52 * u ^ 3 + 36 * u ^ 2 + 12 * u + 1) +
     (1 - t) * t * (2 * (u ^ 8 + 7 * u ^ 7 + 15 * u ^ 6 + 21 * u ^ 5 + 24 * u ^ 4 +
        21 * u ^ 3 + 15 * u ^ 2 + 7 * u + 1)) +
     t ^ 2 * (u ^ 8 + 2 * u ^ 7 + 3 * u ^ 6 + 4 * u ^ 5 + 5 * u ^ 4 +
        4 * u ^ 3 + 3 * u ^ 2 + 2 * u + 1))

private def s1Den (t u : ℝ) : ℝ :=
  (1 - t) * (1 + u) ^ 5 + t * (1 + u ^ 5)

private noncomputable def s1Rat (t u : ℝ) : ℝ :=
  s1Num t u / (s1Den t u) ^ 2

private lemma sectorLengthN_one_psiNorm {t r : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    sectorLengthN (psiNorm t r) 1 = s1Rat t (r ^ 2) := by
  rw [sectorLengthN_psiNorm ht0 ht1]
  have hden : normSqRaw t r = s1Den t (r ^ 2) := by unfold normSqRaw s1Den; ring
  rw [hden]
  unfold s1Rat
  congr 1
  have hsum : sectorLengthN (psiRaw t r) 1 =
      Finset.sum Finset.univ (fun q : Fin 5 =>
        ‖expVal (psiRaw t r) (fun j => if j = q then 1 else 0)‖ ^ 2 +
        ‖expVal (psiRaw t r) (fun j => if j = q then 2 else 0)‖ ^ 2 +
        ‖expVal (psiRaw t r) (fun j => if j = q then 3 else 0)‖ ^ 2) := by
    have hsplit : sectorLengthN (psiRaw t r) 1 =
        Finset.sum Finset.univ (fun q : Fin 5 =>
          Finset.sum (Finset.univ.filter fun a : Fin 4 => a ≠ 0) (fun a =>
            ‖expVal (psiRaw t r) (fun j => if j = q then a else 0)‖ ^ 2)) := by
      symm
      unfold sectorLengthN
      rw [Finset.sum_sigma' Finset.univ (fun _ : Fin 5 => Finset.univ.filter fun a : Fin 4 => a ≠ 0)
        (fun i a => ‖expVal (psiRaw t r) (fun j => if j = i then a else 0)‖ ^ 2)]
      refine Finset.sum_bij (fun p _ => fun j => if j = p.1 then p.2 else 0) ?_ ?_ ?_ ?_
      · intro ⟨i, a⟩ ha
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at ha ⊢
        have hf : (Finset.univ.filter fun j : Fin 5 => (if j = i then a else 0) ≠ 0) = {i} := by
          ext j; by_cases hj : j = i <;> simp [hj, ha]
        rw [hf, Finset.card_singleton]
      · intro ⟨i₁, a₁⟩ ha₁ ⟨i₂, a₂⟩ ha₂ h
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at ha₁ ha₂
        have hi : i₁ = i₂ := by
          by_contra hne; have := congrFun h i₁; simp [hne] at this; exact ha₁ this
        subst hi
        have ha : a₁ = a₂ := by have := congrFun h i₁; simpa using this
        subst ha; rfl
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hw
        have hwi : w i ≠ 0 := by
          have hmem : i ∈ Finset.univ.filter fun j : Fin 5 => w j ≠ 0 := by rw [hi]; simp
          exact (Finset.mem_filter.mp hmem).2
        refine ⟨⟨i, w i⟩, by simp [hwi], ?_⟩
        funext j
        by_cases hj : j = i
        · simp [hj]
        · simp only [hj, ite_false]
          by_contra hne
          have hmem : j ∈ Finset.univ.filter fun k : Fin 5 => w k ≠ 0 := by simp [Ne.symm hne]
          rw [hi] at hmem; exact hj (Finset.mem_singleton.mp hmem)
      · intro _ _; rfl
    rw [hsplit]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hf4 : (Finset.univ.filter fun a : Fin 4 => a ≠ 0) = {1, 2, 3} := by decide
    rw [hf4]
    simp [Finset.sum_insert, add_assoc]
  rw [hsum]
  have hq : ∀ q : Fin 5,
      ‖expVal (psiRaw t r) (fun j => if j = q then 1 else 0)‖ ^ 2 +
      ‖expVal (psiRaw t r) (fun j => if j = q then 2 else 0)‖ ^ 2 +
      ‖expVal (psiRaw t r) (fun j => if j = q then 3 else 0)‖ ^ 2 =
      s1Num t (r ^ 2) / 5 := by
    intro q
    rw [expVal_eq_re_of_star _ (expVal_star _ _),
        expVal_eq_re_of_star _ (expVal_star _ _),
        expVal_eq_re_of_star _ (expVal_star _ _),
        psiRaw_single_X ht0 ht1 q, psiRaw_single_Y t r q, psiRaw_single_Z ht0 ht1 q]
    have hsq : (Real.sqrt (1 - t) * Real.sqrt t) ^ 2 = (1 - t) * t := by
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht1), Real.sq_sqrt ht0]
    have hy : (2 * Real.sqrt (1 - t) * Real.sqrt t * r * (1 - r ^ 8)) ^ 2 =
        4 * ((1 - t) * t) * r ^ 2 * (1 - r ^ 8) ^ 2 := by
      calc (2 * Real.sqrt (1 - t) * Real.sqrt t * r * (1 - r ^ 8)) ^ 2
          = 4 * (Real.sqrt (1 - t) * Real.sqrt t) ^ 2 * r ^ 2 * (1 - r ^ 8) ^ 2 := by ring
        _ = 4 * ((1 - t) * t) * r ^ 2 * (1 - r ^ 8) ^ 2 := by rw [hsq]
    rw [hy]
    unfold s1Num
    ring
  simp_rw [hq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma hasDerivAt_poly8 (c7 c6 c5 c4 c3 c2 c1 : ℝ) (u : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 8 + c7 * x ^ 7 + c6 * x ^ 6 + c5 * x ^ 5 +
        c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + 1)
      (8 * u ^ 7 + 7 * c7 * u ^ 6 + 6 * c6 * u ^ 5 + 5 * c5 * u ^ 4 +
        4 * c4 * u ^ 3 + 3 * c3 * u ^ 2 + 2 * c2 * u + c1) u := by
  have hp : ∀ k : ℕ, HasDerivAt (fun x : ℝ => x ^ k) ((k : ℝ) * u ^ (k - 1)) u :=
    fun k => hasDerivAt_pow k u
  have h := ((((((((hp 8).add ((hp 7).const_mul c7)).add ((hp 6).const_mul c6)).add
    ((hp 5).const_mul c5)).add ((hp 4).const_mul c4)).add ((hp 3).const_mul c3)).add
    ((hp 2).const_mul c2)).add ((hasDerivAt_id u).const_mul c1)).add (hasDerivAt_const u 1)
  refine h.congr_deriv ?_
  norm_num; ring

private lemma s1Rat_strictAntiOn {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    StrictAntiOn (s1Rat t) (Set.Icc 0 1) := by
  have hden_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < s1Den t u := by
    intro u hu
    unfold s1Den
    have h1 : 1 ≤ (1 + u) ^ 5 := one_le_pow₀ (by linarith [hu.1])
    have h2 : 1 ≤ 1 + u ^ 5 := by
      have : 0 ≤ u ^ 5 := pow_nonneg hu.1 5
      linarith
    nlinarith
  have hcont : ContinuousOn (s1Rat t) (Set.Icc 0 1) := by
    unfold s1Rat
    refine ContinuousOn.div ?_ ?_ (fun u hu => ne_of_gt (pow_pos (hden_pos u hu) 2))
    · unfold s1Num; fun_prop
    · unfold s1Den; fun_prop
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) hcont ?_
  intro u hu
  rw [interior_Icc] at hu
  have hu0 : 0 < u := hu.1
  have hu1 : u < 1 := hu.2
  have hdp : 0 < s1Den t u := hden_pos u ⟨le_of_lt hu0, le_of_lt hu1⟩
  let num' : ℝ :=
    5 * (-2 * (1 - u)) *
      ((1 - t) ^ 2 * (u ^ 8 + 12 * u ^ 7 + 36 * u ^ 6 + 52 * u ^ 5 + 54 * u ^ 4 +
          52 * u ^ 3 + 36 * u ^ 2 + 12 * u + 1) +
       (1 - t) * t * (2 * (u ^ 8 + 7 * u ^ 7 + 15 * u ^ 6 + 21 * u ^ 5 + 24 * u ^ 4 +
          21 * u ^ 3 + 15 * u ^ 2 + 7 * u + 1)) +
       t ^ 2 * (u ^ 8 + 2 * u ^ 7 + 3 * u ^ 6 + 4 * u ^ 5 + 5 * u ^ 4 +
          4 * u ^ 3 + 3 * u ^ 2 + 2 * u + 1)) +
    5 * (1 - u) ^ 2 *
      ((1 - t) ^ 2 * (8 * u ^ 7 + 84 * u ^ 6 + 216 * u ^ 5 + 260 * u ^ 4 + 216 * u ^ 3 +
          156 * u ^ 2 + 72 * u + 12) +
       (1 - t) * t * (2 * (8 * u ^ 7 + 49 * u ^ 6 + 90 * u ^ 5 + 105 * u ^ 4 + 96 * u ^ 3 +
          63 * u ^ 2 + 30 * u + 7)) +
       t ^ 2 * (8 * u ^ 7 + 14 * u ^ 6 + 18 * u ^ 5 + 20 * u ^ 4 + 20 * u ^ 3 +
          12 * u ^ 2 + 6 * u + 2))
  let den' : ℝ := 5 * (1 - t) * (1 + u) ^ 4 + 5 * t * u ^ 4
  have hNum : HasDerivAt (s1Num t) num' u := by
    have h1 : HasDerivAt (fun x : ℝ => 5 * (1 - x) ^ 2) (5 * (-2 * (1 - u))) u := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) u :=
        (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
      have hsq := (hsub.pow 2).const_mul 5
      refine hsq.congr_deriv ?_
      norm_num
    have ha := (hasDerivAt_poly8 12 36 52 54 52 36 12 u).const_mul ((1 - t) ^ 2)
    have hb := ((hasDerivAt_poly8 7 15 21 24 21 15 7 u).const_mul 2).const_mul ((1 - t) * t)
    have hc := (hasDerivAt_poly8 2 3 4 5 4 3 2 u).const_mul (t ^ 2)
    have h2 := (ha.add hb).add hc
    exact (h1.mul h2).congr_deriv (by simp only [Pi.add_apply]; ring)
  have hDen : HasDerivAt (s1Den t) den' u := by
    have hadd : HasDerivAt (fun x : ℝ => 1 + x) (0 + 1) u :=
      (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)
    have h1 := (hadd.pow 5).const_mul (1 - t)
    have h2 := ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_pow 5 u)).const_mul t
    exact (h1.add h2).congr_deriv (by norm_num; ring)
  have hRat : HasDerivAt (s1Rat t)
      ((num' * s1Den t u - 2 * s1Num t u * den') / (s1Den t u) ^ 3) u := by
    have hsq := hDen.pow 2
    have hdiv := hNum.div hsq (ne_of_gt (pow_pos hdp 2))
    refine hdiv.congr_deriv ?_
    have hne : s1Den t u ≠ 0 := ne_of_gt hdp
    simp only [Pi.pow_apply]
    field_simp [hne]
    ring
  rw [hRat.deriv]
  refine div_neg_of_neg_of_pos ?_ (pow_pos hdp 3)
  have hident : num' * s1Den t u - 2 * s1Num t u * den' =
      -5 * (1 - u) *
        ((1 - t) ^ 3 * (64 * u ^ 11 + 448 * u ^ 10 + 1344 * u ^ 9 + 2304 * u ^ 8 +
            2688 * u ^ 7 + 2688 * u ^ 6 + 2688 * u ^ 5 + 2304 * u ^ 4 + 1344 * u ^ 3 +
            448 * u ^ 2 + 64 * u) +
         (1 - t) ^ 2 * t * (96 * u ^ 11 + 552 * u ^ 10 + 1312 * u ^ 9 + 1952 * u ^ 8 +
            2432 * u ^ 7 + 2672 * u ^ 6 + 2432 * u ^ 5 + 1952 * u ^ 4 + 1312 * u ^ 3 +
            552 * u ^ 2 + 96 * u) +
         (1 - t) * t ^ 2 * (32 * u ^ 11 + 104 * u ^ 10 + 168 * u ^ 9 + 268 * u ^ 8 +
            424 * u ^ 7 + 504 * u ^ 6 + 424 * u ^ 5 + 268 * u ^ 4 + 168 * u ^ 3 +
            104 * u ^ 2 + 32 * u) +
         t ^ 3 * (20 * u ^ 8 + 20 * u ^ 7 + 20 * u ^ 6 + 20 * u ^ 5 + 20 * u ^ 4)) := by
    dsimp only [num', den', s1Num, s1Den]
    ring
  rw [hident]
  have hA : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hq3 : 0 < 64 * u ^ 11 + 448 * u ^ 10 + 1344 * u ^ 9 + 2304 * u ^ 8 +
      2688 * u ^ 7 + 2688 * u ^ 6 + 2688 * u ^ 5 + 2304 * u ^ 4 + 1344 * u ^ 3 +
      448 * u ^ 2 + 64 * u := by positivity
  have hq0 : 0 < 20 * u ^ 8 + 20 * u ^ 7 + 20 * u ^ 6 + 20 * u ^ 5 + 20 * u ^ 4 := by positivity
  have hsum_pos : 0 <
      (1 - t) ^ 3 * (64 * u ^ 11 + 448 * u ^ 10 + 1344 * u ^ 9 + 2304 * u ^ 8 +
          2688 * u ^ 7 + 2688 * u ^ 6 + 2688 * u ^ 5 + 2304 * u ^ 4 + 1344 * u ^ 3 +
          448 * u ^ 2 + 64 * u) +
      (1 - t) ^ 2 * t * (96 * u ^ 11 + 552 * u ^ 10 + 1312 * u ^ 9 + 1952 * u ^ 8 +
          2432 * u ^ 7 + 2672 * u ^ 6 + 2432 * u ^ 5 + 1952 * u ^ 4 + 1312 * u ^ 3 +
          552 * u ^ 2 + 96 * u) +
      (1 - t) * t ^ 2 * (32 * u ^ 11 + 104 * u ^ 10 + 168 * u ^ 9 + 268 * u ^ 8 +
          424 * u ^ 7 + 504 * u ^ 6 + 424 * u ^ 5 + 268 * u ^ 4 + 168 * u ^ 3 +
          104 * u ^ 2 + 32 * u) +
      t ^ 3 * (20 * u ^ 8 + 20 * u ^ 7 + 20 * u ^ 6 + 20 * u ^ 5 + 20 * u ^ 4) := by
    have hmid1 : 0 ≤ (1 - t) ^ 2 * t * (96 * u ^ 11 + 552 * u ^ 10 + 1312 * u ^ 9 +
        1952 * u ^ 8 + 2432 * u ^ 7 + 2672 * u ^ 6 + 2432 * u ^ 5 + 1952 * u ^ 4 +
        1312 * u ^ 3 + 552 * u ^ 2 + 96 * u) := by positivity
    have hmid2 : 0 ≤ (1 - t) * t ^ 2 * (32 * u ^ 11 + 104 * u ^ 10 + 168 * u ^ 9 +
        268 * u ^ 8 + 424 * u ^ 7 + 504 * u ^ 6 + 424 * u ^ 5 + 268 * u ^ 4 +
        168 * u ^ 3 + 104 * u ^ 2 + 32 * u) := by positivity
    by_cases ht : t = 0
    · subst ht; nlinarith
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      have ht3 : 0 < t ^ 3 * (20 * u ^ 8 + 20 * u ^ 7 + 20 * u ^ 6 + 20 * u ^ 5 + 20 * u ^ 4) :=
        mul_pos (pow_pos htpos 3) hq0
      have hA3 : 0 ≤ (1 - t) ^ 3 * (64 * u ^ 11 + 448 * u ^ 10 + 1344 * u ^ 9 + 2304 * u ^ 8 +
          2688 * u ^ 7 + 2688 * u ^ 6 + 2688 * u ^ 5 + 2304 * u ^ 4 + 1344 * u ^ 3 +
          448 * u ^ 2 + 64 * u) := mul_nonneg (pow_nonneg hA 3) (le_of_lt hq3)
      linarith
  have h1u : 0 < 1 - u := sub_pos.mpr hu1
  nlinarith

private lemma s1_psiNorm_strictAntiOn {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    StrictAntiOn (fun r => sectorLengthN (psiNorm t r) 1) (Set.Icc 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  dsimp only
  rw [sectorLengthN_one_psiNorm ht0 ht1, sectorLengthN_one_psiNorm ht0 ht1]
  have hsq1 : r₁ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith [hr₁.1, hr₁.2]⟩
  have hsq2 : r₂ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith [hr₂.1, hr₂.2]⟩
  have hsq_lt : r₁ ^ 2 < r₂ ^ 2 := by nlinarith [hr₁.1, hr₂.1]
  exact s1Rat_strictAntiOn ht0 ht1 hsq1 hsq2 hsq_lt

private lemma s1_psiNorm_zero {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    sectorLengthN (psiNorm t 0) 1 = 5 := by
  rw [sectorLengthN_one_psiNorm ht0 ht1]
  unfold s1Rat s1Num s1Den
  have h1 : (1 - t) * (1 + (0 : ℝ) ^ 2) ^ 5 + t * (1 + ((0 : ℝ) ^ 2) ^ 5) = 1 := by ring
  rw [h1]
  ring

private lemma s1_psiNorm_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    sectorLengthN (psiNorm t 1) 1 = 0 := by
  rw [sectorLengthN_one_psiNorm ht0 ht1]
  have h0 : s1Num t (1 ^ 2) = 0 := by unfold s1Num; ring
  rw [s1Rat, h0, zero_div]

private lemma wt5_swapOn_add (S : Finset (Fin 5)) (x₁ x₂ : Fin 5 → Fin 2) :
    wt5 (swapOn S x₁ x₂) + wt5 (swapOn S x₂ x₁) = wt5 x₁ + wt5 x₂ := by
  unfold wt5 swapOn
  by_cases h0 : (0 : Fin 5) ∈ S <;> by_cases h1 : (1 : Fin 5) ∈ S <;>
    by_cases h2 : (2 : Fin 5) ∈ S <;> by_cases h3 : (3 : Fin 5) ∈ S <;>
    by_cases h4 : (4 : Fin 5) ∈ S <;> simp [h0, h1, h2, h3, h4] <;> omega

private lemma projT_eq_zero_of_eq_on_T {n : ℕ} (T : Finset (Fin n)) (ψ : (Fin n → Fin 2) → ℂ)
    (x₁ x₂ : Fin n → Fin 2) (i : Fin n) (hiT : i ∈ T) (heq : x₁ i = x₂ i) :
    projT T ψ x₁ x₂ = 0 := by
  have h : projT T ψ x₁ x₂ = -projT T ψ x₁ x₂ := by
    unfold projT
    rw [← Finset.sum_neg_distrib]
    let e : Equiv.Perm (Finset (Fin n)) :=
      ⟨fun S => symmDiff S {i}, fun S => symmDiff S {i},
       fun S => symmDiff_symmDiff_cancel_right {i} S,
       fun S => symmDiff_symmDiff_cancel_right {i} S⟩
    refine Finset.sum_equiv e (by simp) fun S _ => ?_
    change ((-1 : ℂ) ^ (S ∩ T).card) * ψ (swapOn S x₁ x₂) * ψ (swapOn S x₂ x₁) =
      -((-1 : ℂ) ^ ((symmDiff S {i}) ∩ T).card *
        ψ (swapOn (symmDiff S {i}) x₁ x₂) * ψ (swapOn (symmDiff S {i}) x₂ x₁))
    have hsw1 : swapOn (symmDiff S {i}) x₁ x₂ = swapOn S x₁ x₂ := by
      ext j
      by_cases hj : j = i
      · subst hj; by_cases hS : j ∈ S <;> simp [swapOn, hS, heq]
      · have hmem : j ∈ symmDiff S {i} ↔ j ∈ S := by
          simp [symmDiff, Finset.mem_sdiff, hj]
        by_cases hS : j ∈ S <;> simp [swapOn, hmem, hS]
    have hsw2 : swapOn (symmDiff S {i}) x₂ x₁ = swapOn S x₂ x₁ := by
      ext j
      by_cases hj : j = i
      · subst hj; by_cases hS : j ∈ S <;> simp [swapOn, hS, heq]
      · have hmem : j ∈ symmDiff S {i} ↔ j ∈ S := by
          simp [symmDiff, Finset.mem_sdiff, hj]
        by_cases hS : j ∈ S <;> simp [swapOn, hmem, hS]
    have hpow : ((-1 : ℂ) ^ ((symmDiff S {i}) ∩ T).card) = -((-1 : ℂ) ^ (S ∩ T).card) := by
      rw [← neg_one_pow_symmDiff_inter S {i} T]
      have hinter : ({i} ∩ T : Finset (Fin n)) = {i} := by
        ext j; simp [hiT]
      rw [hinter, Finset.card_singleton]; ring
    rw [hsw1, hsw2, hpow]; ring
  have h2 : (2 : ℂ) * projT T ψ x₁ x₂ = 0 := by
    calc (2 : ℂ) * projT T ψ x₁ x₂ = projT T ψ x₁ x₂ + projT T ψ x₁ x₂ := by ring
      _ = projT T ψ x₁ x₂ + (-projT T ψ x₁ x₂) := by conv_rhs => rw [← h]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma projT_plusL_card4_anti (k : Fin 5) (x₁ : Fin 5 → Fin 2) (b : Fin 2) :
    Finset.sum Finset.univ (fun S : Finset (Fin 5) =>
      ((-1 : ℤ) ^ (S ∩ Finset.univ.erase k).card) *
        plusL (swapOn S x₁ (fun j => if j = k then b else 1 - x₁ j)) *
        plusL (swapOn S (fun j => if j = k then b else 1 - x₁ j) x₁)) = 0 := by
  revert k x₁ b
  decide

private lemma s2_psiNorm_t0 (r : ℝ) :
    sectorLengthN (psiNorm 0 r) 2 = 2 * sectorLengthN (psiNorm 0 r) 1 := by
  have hrel := five_qubit_relations (psiNorm 0 r) (psiNorm_unit le_rfl zero_le_one)
  have hzero : Finset.sum (Finset.univ.filter fun T : Finset (Fin 5) => T.card = 4) (fun T =>
      Finset.sum Finset.univ (fun x₁ : Fin 5 → Fin 2 =>
        Finset.sum Finset.univ (fun x₂ : Fin 5 → Fin 2 =>
          ‖projT T (psiNorm 0 r) x₁ x₂‖ ^ 2))) = 0 := by
    refine Finset.sum_eq_zero fun T hT => Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    have hp : projT T (psiNorm 0 r) x₁ x₂ = 0 := by
      by_cases heq : ∃ i ∈ T, x₁ i = x₂ i
      · rcases heq with ⟨i, hiT, hi⟩
        exact projT_eq_zero_of_eq_on_T T (psiNorm 0 r) x₁ x₂ i hiT hi
      · push Not at heq
        have hc : Tᶜ.card = 1 := by
          rw [Finset.card_compl, Fintype.card_fin, hT]
        obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc
        have hTk : T = Finset.univ.erase k := by
          ext i
          have h1 : i ∈ T ↔ i ∉ Tᶜ := by simp
          rw [h1, hk]; simp
        have hx2 : x₂ = fun j => if j = k then x₂ k else 1 - x₁ j := by
          funext j
          by_cases hjk : j = k
          · simp [hjk]
          · simp only [hjk, ite_false]
            have hjT : j ∈ T := by rw [hTk]; simp [hjk]
            have hne := heq j hjT
            rcases fin2_cases (x₁ j) with h1 | h1 <;>
              rcases fin2_cases (x₂ j) with h2 | h2 <;> simp_all
        rw [hTk, hx2]
        unfold projT psiNorm psiRaw
        let y2 : Fin 5 → Fin 2 := fun j => if j = k then x₂ k else 1 - x₁ j
        have hfac : ∀ S : Finset (Fin 5),
            ((-1 : ℂ) ^ (S ∩ Finset.univ.erase k).card) *
              ((⟨Real.sqrt (1 - 0) * (plusL (swapOn S x₁ y2) : ℝ) * r ^ wt5 (swapOn S x₁ y2),
                 Real.sqrt 0 * (ghz5 (swapOn S x₁ y2) : ℝ) * r ^ wt5 (swapOn S x₁ y2)⟩ : ℂ) /
                (Real.sqrt (normSqRaw 0 r) : ℂ)) *
              ((⟨Real.sqrt (1 - 0) * (plusL (swapOn S y2 x₁) : ℝ) * r ^ wt5 (swapOn S y2 x₁),
                 Real.sqrt 0 * (ghz5 (swapOn S y2 x₁) : ℝ) * r ^ wt5 (swapOn S y2 x₁)⟩ : ℂ) /
                (Real.sqrt (normSqRaw 0 r) : ℂ)) =
            (((r ^ (wt5 x₁ + wt5 y2) : ℝ) : ℂ) / ((Real.sqrt (normSqRaw 0 r) : ℂ) ^ 2)) *
              (((((-1 : ℤ) ^ (S ∩ Finset.univ.erase k).card) *
                plusL (swapOn S x₁ y2) * plusL (swapOn S y2 x₁) : ℤ) : ℂ)) := by
          intro S
          have hmk : ∀ (z g : ℤ) (m : ℕ),
              (⟨Real.sqrt (1 - 0) * (z : ℝ) * r ^ m, Real.sqrt 0 * (g : ℝ) * r ^ m⟩ : ℂ) =
              ((z : ℂ) * ((r ^ m : ℝ) : ℂ)) := by
            intro z g m
            apply Complex.ext
            · simp [-Complex.ofReal_pow]
            · simp [-Complex.ofReal_pow]
          rw [hmk, hmk]
          have hwt := wt5_swapOn_add S x₁ y2
          have hpow : ((r ^ wt5 (swapOn S x₁ y2) : ℝ) : ℂ) * ((r ^ wt5 (swapOn S y2 x₁) : ℝ) : ℂ) =
              ((r ^ (wt5 x₁ + wt5 y2) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, ← pow_add, hwt]
          have hring : ((-1 : ℂ) ^ (S ∩ Finset.univ.erase k).card) *
              ((plusL (swapOn S x₁ y2) : ℂ) * ((r ^ wt5 (swapOn S x₁ y2) : ℝ) : ℂ) /
                (Real.sqrt (normSqRaw 0 r) : ℂ)) *
              ((plusL (swapOn S y2 x₁) : ℂ) * ((r ^ wt5 (swapOn S y2 x₁) : ℝ) : ℂ) /
                (Real.sqrt (normSqRaw 0 r) : ℂ)) =
              ((((r ^ wt5 (swapOn S x₁ y2) : ℝ) : ℂ) * ((r ^ wt5 (swapOn S y2 x₁) : ℝ) : ℂ)) /
                (Real.sqrt (normSqRaw 0 r) : ℂ) ^ 2) *
                (((-1 : ℂ) ^ (S ∩ Finset.univ.erase k).card) *
                  (plusL (swapOn S x₁ y2) : ℂ) * (plusL (swapOn S y2 x₁) : ℂ)) := by ring
          rw [hring, hpow]; simp [Int.cast_mul, Int.cast_pow]
        rw [show (fun j => if j = k then x₂ k else 1 - x₁ j) = y2 from rfl]
        rw [Finset.sum_congr rfl (fun S _ => hfac S), ← Finset.mul_sum, ← Int.cast_sum,
          projT_plusL_card4_anti k x₁ (x₂ k), Int.cast_zero, mul_zero]
    rw [hp, norm_zero, sq, mul_zero]
  linarith [hrel.2.2.2]

private lemma s2_psiNorm_t1 (r : ℝ) :
    sectorLengthN (psiNorm 1 r) 2 = 10 := by
  rw [sectorLengthN_psiNorm zero_le_one le_rfl]
  have hden : normSqRaw 1 r = 1 + r ^ 10 := by unfold normSqRaw; ring
  rw [hden]
  have hpos : 0 < 1 + r ^ 10 := by
    have : 0 ≤ r ^ 10 := by positivity
    linarith
  have hpsi : ∀ x : Fin 5 → Fin 2,
      psiRaw 1 r x = if (∀ i, x i = 0) then Complex.I
        else if (∀ i, x i = 1) then Complex.I * ((r ^ 5 : ℝ) : ℂ) else 0 := by
    intro x
    unfold psiRaw ghz5
    by_cases h0 : ∀ i : Fin 5, x i = 0
    · have hw : wt5 x = 0 := by unfold wt5; simp [h0]
      apply Complex.ext <;> simp [h0, hw]
    · by_cases h1 : ∀ i : Fin 5, x i = 1
      · have hw : wt5 x = 5 := by unfold wt5; simp [h1]
        apply Complex.ext <;> simp [-Complex.ofReal_pow, h1, hw]
      · apply Complex.ext <;> simp [h0, h1]
  have hexp_w : ∀ w : Fin 5 → Fin 4,
      (Finset.univ.filter fun i : Fin 5 => w i ≠ 0).card = 2 →
      ‖expVal (psiRaw 1 r) w‖ ^ 2 =
        if (∀ i : Fin 5, w i = 0 ∨ w i = 3) then (1 + r ^ 10) ^ 2 else 0 := by
    intro w hw
    let x0 : Fin 5 → Fin 2 := fun _ => 0
    let x1 : Fin 5 → Fin 2 := fun _ => 1
    have hxne : x0 ≠ x1 := by intro h; have := congrFun h 0; simp [x0, x1] at this
    have hexp2 : expVal (psiRaw 1 r) w =
        Finset.prod Finset.univ (fun i : Fin 5 => pauliEntry (w i) 0 0) +
        ((r ^ 5 : ℝ) : ℂ) * Finset.prod Finset.univ (fun i : Fin 5 => pauliEntry (w i) 0 1) +
        ((r ^ 5 : ℝ) : ℂ) * Finset.prod Finset.univ (fun i : Fin 5 => pauliEntry (w i) 1 0) +
        ((r ^ 10 : ℝ) : ℂ) * Finset.prod Finset.univ (fun i : Fin 5 => pauliEntry (w i) 1 1) := by
      unfold expVal
      have hsupp : ∀ x : Fin 5 → Fin 2, x ≠ x0 → x ≠ x1 → psiRaw 1 r x = 0 := by
        intro x h0 h1
        rw [hpsi]
        have hn0 : ¬ (∀ i, x i = 0) := fun h => h0 (funext h)
        have hn1 : ¬ (∀ i, x i = 1) := fun h => h1 (funext h)
        simp [hn0, hn1]
      rw [← Finset.sum_subset (Finset.subset_univ ({x0, x1} : Finset (Fin 5 → Fin 2)))]
      · rw [Finset.sum_pair hxne]
        have hinner : ∀ x : Fin 5 → Fin 2,
            Finset.sum Finset.univ (fun y : Fin 5 → Fin 2 =>
              star (psiRaw 1 r x) *
                (Finset.prod Finset.univ fun i : Fin 5 => pauliEntry (w i) (x i) (y i)) *
                psiRaw 1 r y) =
            star (psiRaw 1 r x) *
              (Finset.prod Finset.univ fun i : Fin 5 => pauliEntry (w i) (x i) 0) * psiRaw 1 r x0 +
            star (psiRaw 1 r x) *
              (Finset.prod Finset.univ fun i : Fin 5 => pauliEntry (w i) (x i) 1) * psiRaw 1 r x1 := by
          intro x
          rw [← Finset.sum_subset (Finset.subset_univ ({x0, x1} : Finset (Fin 5 → Fin 2)))]
          · rw [Finset.sum_pair hxne]
          · intro y _ hy
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
            rw [hsupp y hy.1 hy.2, mul_zero]
        rw [hinner x0, hinner x1]
        have hv0 : psiRaw 1 r x0 = Complex.I := by rw [hpsi]; simp [x0]
        have hv1 : psiRaw 1 r x1 = Complex.I * ((r ^ 5 : ℝ) : ℂ) := by rw [hpsi]; simp [x1]
        have hstar0 : star (psiRaw 1 r x0) = -Complex.I := by
          rw [hv0, Complex.star_def, Complex.conj_I]
        have hstar1 : star (psiRaw 1 r x1) = -Complex.I * ((r ^ 5 : ℝ) : ℂ) := by
          rw [hv1, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
        rw [hstar0, hstar1, hv0, hv1]
        have hI : (-Complex.I) * Complex.I = 1 := by simp
        have hr10 : ((r ^ 5 : ℝ) : ℂ) * ((r ^ 5 : ℝ) : ℂ) = ((r ^ 10 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]; congr 1; ring
        have hx00 : ∀ i, x0 i = 0 := fun _ => rfl
        have hx11 : ∀ i, x1 i = 1 := fun _ => rfl
        simp_rw [hx00, hx11]
        calc -Complex.I * (∏ i, pauliEntry (w i) 0 0) * Complex.I +
              -Complex.I * (∏ i, pauliEntry (w i) 0 1) * (Complex.I * ((r ^ 5 : ℝ) : ℂ)) +
              (-Complex.I * ((r ^ 5 : ℝ) : ℂ) * (∏ i, pauliEntry (w i) 1 0) * Complex.I +
               -Complex.I * ((r ^ 5 : ℝ) : ℂ) * (∏ i, pauliEntry (w i) 1 1) *
                 (Complex.I * ((r ^ 5 : ℝ) : ℂ)))
            = ((-Complex.I) * Complex.I) * (∏ i, pauliEntry (w i) 0 0) +
              ((-Complex.I) * Complex.I) * ((r ^ 5 : ℝ) : ℂ) * (∏ i, pauliEntry (w i) 0 1) +
              ((-Complex.I) * Complex.I) * ((r ^ 5 : ℝ) : ℂ) * (∏ i, pauliEntry (w i) 1 0) +
              ((-Complex.I) * Complex.I) * (((r ^ 5 : ℝ) : ℂ) * ((r ^ 5 : ℝ) : ℂ)) *
                (∏ i, pauliEntry (w i) 1 1) := by ring
          _ = _ := by rw [hI, hr10]; ring
      · intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        exact Finset.sum_eq_zero fun y _ => by rw [hsupp x hx.1 hx.2, star_zero, zero_mul, zero_mul]
    rw [hexp2]
    have hzero_i : ∃ i : Fin 5, w i = 0 := by
      by_contra hall
      push Not at hall
      have : (Finset.univ.filter fun i : Fin 5 => w i ≠ 0) = Finset.univ := by
        ext i; simp [hall i]
      rw [this, Finset.card_univ, Fintype.card_fin] at hw
      omega
    rcases hzero_i with ⟨i0, hi0⟩
    have hoff1 : Finset.prod Finset.univ (fun i : Fin 5 => pauliEntry (w i) 0 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0, pauliEntry])
    have hoff2 : Finset.prod Finset.univ (fun i : Fin 5 => pauliEntry (w i) 1 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0, pauliEntry])
    rw [hoff1, hoff2, mul_zero, add_zero, add_zero]
    by_cases hZ : ∀ i : Fin 5, w i = 0 ∨ w i = 3
    · have hite : (if ∀ i : Fin 5, w i = 0 ∨ w i = 3 then (1 + r ^ 10) ^ 2 else 0) =
          (1 + r ^ 10) ^ 2 := by simp [hZ]
      rw [hite]
      have hd0 : Finset.prod Finset.univ (fun i : Fin 5 => pauliEntry (w i) 0 0) = 1 :=
        Finset.prod_eq_one fun i _ => by rcases hZ i with h | h <;> simp [h, pauliEntry]
      have hd1 : Finset.prod Finset.univ (fun i : Fin 5 => pauliEntry (w i) 1 1) = 1 := by
        have hfac : ∀ i : Fin 5, pauliEntry (w i) 1 1 = if w i ≠ 0 then (-1 : ℂ) else 1 := by
          intro i; rcases hZ i with h | h <;> simp [h, pauliEntry]
        simp_rw [hfac]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hw]
        norm_num
      rw [hd0, hd1, mul_one]
      have hcast : (1 : ℂ) + ((r ^ 10 : ℝ) : ℂ) = ((1 + r ^ 10 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hpos)]
    · have hite : (if ∀ i : Fin 5, w i = 0 ∨ w i = 3 then (1 + r ^ 10) ^ 2 else 0) = 0 := by
        simp [hZ]
      rw [hite]
      push Not at hZ
      rcases hZ with ⟨i1, hi10, hi13⟩
      have h12 : w i1 = 1 ∨ w i1 = 2 := by
        have hlt := (w i1).isLt
        have h0 : (w i1).val ≠ 0 := fun h => hi10 (Fin.ext h)
        have h3 : (w i1).val ≠ 3 := fun h => hi13 (Fin.ext h)
        have : (w i1).val = 1 ∨ (w i1).val = 2 := by omega
        rcases this with h | h
        · left; exact Fin.ext h
        · right; exact Fin.ext h
      have hd0 : Finset.prod Finset.univ (fun i : Fin 5 => pauliEntry (w i) 0 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i1) (by rcases h12 with h | h <;> simp [h, pauliEntry])
      have hd1 : Finset.prod Finset.univ (fun i : Fin 5 => pauliEntry (w i) 1 1) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i1) (by rcases h12 with h | h <;> simp [h, pauliEntry])
      rw [hd0, hd1, mul_zero, add_zero, norm_zero, sq, mul_zero]
  unfold sectorLengthN
  have hsum : Finset.sum
      (Finset.univ.filter fun w : Fin 5 → Fin 4 =>
        (Finset.univ.filter fun i : Fin 5 => w i ≠ 0).card = 2)
      (fun w => ‖expVal (psiRaw 1 r) w‖ ^ 2) =
      10 * (1 + r ^ 10) ^ 2 := by
    have h1 : Finset.sum
        (Finset.univ.filter fun w : Fin 5 → Fin 4 =>
          (Finset.univ.filter fun i : Fin 5 => w i ≠ 0).card = 2)
        (fun w => ‖expVal (psiRaw 1 r) w‖ ^ 2) =
        Finset.sum
        (Finset.univ.filter fun w : Fin 5 → Fin 4 =>
          (Finset.univ.filter fun i : Fin 5 => w i ≠ 0).card = 2)
        (fun w => if (∀ i : Fin 5, w i = 0 ∨ w i = 3) then (1 + r ^ 10) ^ 2 else 0) :=
      Finset.sum_congr rfl fun w hw => hexp_w w (Finset.mem_filter.mp hw).2
    rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.filter fun w : Fin 5 → Fin 4 =>
        (Finset.univ.filter fun i : Fin 5 => w i ≠ 0).card = 2).filter
        fun w => ∀ i : Fin 5, w i = 0 ∨ w i = 3).card = 10 := by decide
    rw [hcard]; norm_num
  rw [hsum]
  have hne : (1 + r ^ 10) ^ 2 ≠ 0 := ne_of_gt (pow_pos hpos 2)
  field_simp [hne]

private lemma continuousOn_sectorLengthN_psiNorm (m : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => sectorLengthN (psiNorm p.1 p.2) m)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  have hraw : Continuous (fun p : ℝ × ℝ => sectorLengthN (psiRaw p.1 p.2) m) := by
    unfold sectorLengthN expVal
    refine continuous_finsetSum _ fun w _ => ?_
    refine Continuous.pow (Continuous.norm ?_) 2
    refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => ?_
    have hpsi : ∀ z : Fin 5 → Fin 2, Continuous (fun p : ℝ × ℝ => psiRaw p.1 p.2 z) := by
      intro z
      have heq : (fun p : ℝ × ℝ => psiRaw p.1 p.2 z) =
          fun p : ℝ × ℝ =>
            ((Real.sqrt (1 - p.1) * (plusL z : ℝ) * p.2 ^ wt5 z : ℝ) : ℂ) +
            ((Real.sqrt p.1 * (ghz5 z : ℝ) * p.2 ^ wt5 z : ℝ) : ℂ) * Complex.I := by
        funext p
        apply Complex.ext
        · simp [-Complex.ofReal_pow, psiRaw]
        · simp [-Complex.ofReal_pow, psiRaw]
      rw [heq]
      fun_prop
    exact ((continuous_star.comp (hpsi x)).mul continuous_const).mul (hpsi y)
  have hden : Continuous (fun p : ℝ × ℝ => (normSqRaw p.1 p.2) ^ 2) := by
    unfold normSqRaw; fun_prop
  have hdiv : ContinuousOn (fun p : ℝ × ℝ => sectorLengthN (psiRaw p.1 p.2) m / (normSqRaw p.1 p.2) ^ 2)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    refine ContinuousOn.div hraw.continuousOn hden.continuousOn fun p hp => ?_
    exact ne_of_gt (pow_pos (lt_of_lt_of_le zero_lt_one (normSqRaw_ge_one hp.1.1 hp.1.2)) 2)
  refine hdiv.congr fun p hp => ?_
  exact sectorLengthN_psiNorm hp.1.1 hp.1.2 m

private lemma continuousOn_s2_slice_r (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) :
    ContinuousOn (fun t : ℝ => sectorLengthN (psiNorm t r) m) (Set.Icc 0 1) := by
  have hpair : ContinuousOn (fun t : ℝ => (t, r)) (Set.Icc 0 1) :=
    continuousOn_id.prodMk continuousOn_const
  exact ContinuousOn.comp (g := fun p : ℝ × ℝ => sectorLengthN (psiNorm p.1 p.2) m)
    (f := fun t : ℝ => (t, r)) (continuousOn_sectorLengthN_psiNorm m) hpair
    (fun t ht => ⟨ht, hr⟩)

private lemma continuousOn_s1_slice_t (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (fun r : ℝ => sectorLengthN (psiNorm t r) 1) (Set.Icc 0 1) := by
  have hpair : ContinuousOn (fun r : ℝ => (t, r)) (Set.Icc 0 1) :=
    continuousOn_const.prodMk continuousOn_id
  exact ContinuousOn.comp (g := fun p : ℝ × ℝ => sectorLengthN (psiNorm p.1 p.2) 1)
    (f := fun r : ℝ => (t, r)) (continuousOn_sectorLengthN_psiNorm 1) hpair
    (fun r hr => ⟨ht, hr⟩)

private lemma backward_exists (s1 s2 : ℝ)
    (hs1_0 : 0 ≤ s1) (hs1_5 : s1 ≤ 5) (hs2_lo : 2 * s1 ≤ s2) (hs2_hi : s2 ≤ 10) :
    ∃ ψ : (Fin 5 → Fin 2) → ℂ,
      Finset.sum Finset.univ (fun x => ‖ψ x‖ ^ 2) = 1 ∧
      sectorLengthN ψ 1 = s1 ∧ sectorLengthN ψ 2 = s2 := by
  by_cases h0 : s1 = 0
  · subst h0
    have hcont : ContinuousOn (fun t : ℝ => sectorLengthN (psiNorm t 1) 2) (Set.Icc 0 1) :=
      continuousOn_s2_slice_r 1 ⟨zero_le_one, le_rfl⟩ 2
    have hg0 : sectorLengthN (psiNorm 0 1) 2 = 0 := by
      rw [s2_psiNorm_t0, s1_psiNorm_one le_rfl zero_le_one]; ring
    have hg1 : sectorLengthN (psiNorm 1 1) 2 = 10 := s2_psiNorm_t1 1
    have hmem : s2 ∈ Set.Icc (sectorLengthN (psiNorm 0 1) 2) (sectorLengthN (psiNorm 1 1) 2) := by
      rw [hg0, hg1]; exact ⟨by linarith, hs2_hi⟩
    obtain ⟨t, ht, hst⟩ := intermediate_value_Icc zero_le_one hcont hmem
    exact ⟨psiNorm t 1, psiNorm_unit ht.1 ht.2, s1_psiNorm_one ht.1 ht.2, hst⟩
  · by_cases h5 : s1 = 5
    · subst h5
      have hs2_eq : s2 = 10 := by linarith
      subst hs2_eq
      refine ⟨psiNorm 0 0, psiNorm_unit le_rfl zero_le_one, s1_psiNorm_zero le_rfl zero_le_one, ?_⟩
      rw [s2_psiNorm_t0, s1_psiNorm_zero le_rfl zero_le_one]; ring
    · have hex_r : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ∃ r ∈ Set.Icc (0 : ℝ) 1, sectorLengthN (psiNorm t r) 1 = s1 := by
        intro t ht
        have hcont := continuousOn_s1_slice_t t ht
        have hmem : s1 ∈ Set.Icc (sectorLengthN (psiNorm t 1) 1) (sectorLengthN (psiNorm t 0) 1) := by
          rw [s1_psiNorm_one ht.1 ht.2, s1_psiNorm_zero ht.1 ht.2]
          exact ⟨hs1_0, hs1_5⟩
        exact intermediate_value_Icc' zero_le_one hcont hmem
      let rOf : ℝ → ℝ := fun t =>
        if ht : t ∈ Set.Icc (0 : ℝ) 1 then (hex_r t ht).choose else 0
      have hrOf_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, rOf t ∈ Set.Icc (0 : ℝ) 1 := by
        intro t ht; simp only [rOf, ht, dite_true]; exact (hex_r t ht).choose_spec.1
      have hrOf_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, sectorLengthN (psiNorm t (rOf t)) 1 = s1 := by
        intro t ht; simp only [rOf, ht, dite_true]; exact (hex_r t ht).choose_spec.2
      have hrOf_ioo : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < rOf t ∧ rOf t < 1 := by
        intro t ht
        have hm := hrOf_mem t ht
        have heq := hrOf_eq t ht
        constructor
        · by_contra hle
          have hr0 : rOf t = 0 := le_antisymm (not_lt.mp hle) hm.1
          rw [hr0, s1_psiNorm_zero ht.1 ht.2] at heq; exact h5 heq.symm
        · by_contra hge
          have hr1 : rOf t = 1 := le_antisymm hm.2 (not_lt.mp hge)
          rw [hr1, s1_psiNorm_one ht.1 ht.2] at heq; exact h0 heq.symm
      have hrOf_cont : ContinuousOn rOf (Set.Icc 0 1) := by
        rw [Metric.continuousOn_iff]
        intro t₀ ht₀ ε hε
        obtain ⟨hr0_pos, hr0_lt1⟩ := hrOf_ioo t₀ ht₀
        set rL : ℝ := max 0 (rOf t₀ - ε / 2)
        set rR : ℝ := min 1 (rOf t₀ + ε / 2)
        have hrL_mem : rL ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩
        have hrR_mem : rR ∈ Set.Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (by linarith), min_le_left _ _⟩
        have hrL_lt : rL < rOf t₀ := max_lt hr0_pos (by linarith)
        have hrR_gt : rOf t₀ < rR := lt_min hr0_lt1 (by linarith)
        have hanti0 := s1_psiNorm_strictAntiOn ht₀.1 ht₀.2
        have hL_gt : s1 < sectorLengthN (psiNorm t₀ rL) 1 := by
          rw [← hrOf_eq t₀ ht₀]; exact hanti0 hrL_mem (hrOf_mem t₀ ht₀) hrL_lt
        have hR_lt : sectorLengthN (psiNorm t₀ rR) 1 < s1 := by
          rw [← hrOf_eq t₀ ht₀]; exact hanti0 (hrOf_mem t₀ ht₀) hrR_mem hrR_gt
        have hcontL := continuousOn_s2_slice_r rL hrL_mem 1
        have hcontR := continuousOn_s2_slice_r rR hrR_mem 1
        rw [Metric.continuousOn_iff] at hcontL hcontR
        obtain ⟨δL, hδL_pos, hδL⟩ := hcontL t₀ ht₀ (sectorLengthN (psiNorm t₀ rL) 1 - s1) (by linarith)
        obtain ⟨δR, hδR_pos, hδR⟩ := hcontR t₀ ht₀ (s1 - sectorLengthN (psiNorm t₀ rR) 1) (by linarith)
        refine ⟨min δL δR, lt_min hδL_pos hδR_pos, fun t ht hdist => ?_⟩
        have h1 := hδL t ht (lt_of_lt_of_le hdist (min_le_left _ _))
        have h2 := hδR t ht (lt_of_lt_of_le hdist (min_le_right _ _))
        rw [Real.dist_eq] at h1 h2 ⊢
        have hL_t : s1 < sectorLengthN (psiNorm t rL) 1 := by linarith [(abs_lt.mp h1).1]
        have hR_t : sectorLengthN (psiNorm t rR) 1 < s1 := by linarith [(abs_lt.mp h2).2]
        have hanti := s1_psiNorm_strictAntiOn ht.1 ht.2
        have hrt_gt : rL < rOf t := by
          by_contra hle
          have hcmp : sectorLengthN (psiNorm t rL) 1 ≤ sectorLengthN (psiNorm t (rOf t)) 1 :=
            hanti.antitoneOn (hrOf_mem t ht) hrL_mem (not_lt.mp hle)
          rw [hrOf_eq t ht] at hcmp; linarith
        have hrt_lt : rOf t < rR := by
          by_contra hge
          have hcmp : sectorLengthN (psiNorm t (rOf t)) 1 ≤ sectorLengthN (psiNorm t rR) 1 :=
            hanti.antitoneOn hrR_mem (hrOf_mem t ht) (not_lt.mp hge)
          rw [hrOf_eq t ht] at hcmp; linarith
        have hlo : rOf t₀ - ε / 2 < rOf t := lt_of_le_of_lt (le_max_right _ _) hrt_gt
        have hhi : rOf t < rOf t₀ + ε / 2 := lt_of_lt_of_le hrt_lt (min_le_right _ _)
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hg_cont : ContinuousOn (fun t : ℝ => sectorLengthN (psiNorm t (rOf t)) 2) (Set.Icc 0 1) :=
        ContinuousOn.comp (g := fun p : ℝ × ℝ => sectorLengthN (psiNorm p.1 p.2) 2)
          (f := fun t : ℝ => (t, rOf t)) (continuousOn_sectorLengthN_psiNorm 2)
          (continuousOn_id.prodMk hrOf_cont)
          (fun t ht => ⟨ht, hrOf_mem t ht⟩)
      have hg0 : sectorLengthN (psiNorm 0 (rOf 0)) 2 = 2 * s1 := by
        rw [s2_psiNorm_t0, hrOf_eq 0 ⟨le_rfl, zero_le_one⟩]
      have hg1 : sectorLengthN (psiNorm 1 (rOf 1)) 2 = 10 := s2_psiNorm_t1 (rOf 1)
      have hmem : s2 ∈ Set.Icc (sectorLengthN (psiNorm 0 (rOf 0)) 2)
          (sectorLengthN (psiNorm 1 (rOf 1)) 2) := by
        rw [hg0, hg1]; exact ⟨hs2_lo, hs2_hi⟩
      obtain ⟨t, ht, hst⟩ := intermediate_value_Icc zero_le_one hg_cont hmem
      exact ⟨psiNorm t (rOf t), psiNorm_unit ht.1 ht.2, hrOf_eq t ht, hst⟩

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  dsimp only
  intro s
  constructor
  · rintro ⟨ψ, hnorm, hs⟩
    have hs_eq : ∀ m : Fin 5, s m = sectorLengthN ψ (m.val + 1) := fun m => hs m
    have hs0 : s 0 = sectorLengthN ψ 1 := hs_eq 0
    have hs1 : s 1 = sectorLengthN ψ 2 := hs_eq 1
    have hs2 : s 2 = sectorLengthN ψ 3 := hs_eq 2
    have hs3 : s 3 = sectorLengthN ψ 4 := hs_eq 3
    have hs4 : s 4 = sectorLengthN ψ 5 := hs_eq 4
    have hrel := five_qubit_relations ψ hnorm
    have hnonneg_s0 : 0 ≤ sectorLengthN ψ 1 :=
      Finset.sum_nonneg fun w _ => sq_nonneg _
    have hnonneg_proj : 0 ≤
        Finset.sum (Finset.univ.filter fun T : Finset (Fin 5) => T.card = 4) (fun T =>
          Finset.sum Finset.univ (fun x₁ : Fin 5 → Fin 2 =>
            Finset.sum Finset.univ (fun x₂ : Fin 5 → Fin 2 =>
              ‖projT T ψ x₁ x₂‖ ^ 2))) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle5 := five_qubit_s1_le_five ψ hnorm
    have hle10 := five_qubit_s2_le_ten ψ hnorm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs0]; exact hnonneg_s0
    · rw [hs0]; exact hle5
    · rw [hs0, hs1]; linarith [hrel.2.2.2]
    · rw [hs1]; exact hle10
    · rw [hs0, hs1, hs2]; exact hrel.1
    · rw [hs1, hs3]; exact hrel.2.1
    · rw [hs0, hs1, hs4]; exact hrel.2.2.1
  · rintro ⟨hs0_lo, hs0_hi, hs1_lo, hs1_hi, hs2, hs3, hs4⟩
    obtain ⟨ψ, hnorm, h1, h2⟩ := backward_exists (s 0) (s 1) hs0_lo hs0_hi hs1_lo hs1_hi
    have hrel := five_qubit_relations ψ hnorm
    refine ⟨ψ, hnorm, fun m => ?_⟩
    change s m = sectorLengthN ψ (m.val + 1)
    fin_cases m
    · exact h1.symm
    · exact h2.symm
    · change s 2 = sectorLengthN ψ 3; linarith [hrel.1]
    · change s 3 = sectorLengthN ψ 4; linarith [hrel.2.1]
    · change s 4 = sectorLengthN ψ 5; linarith [hrel.2.2.1]
