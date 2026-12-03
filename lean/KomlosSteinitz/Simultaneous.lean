import KomlosSteinitz.Main
import OAI.Analysis.Steinitz.SigningData

/-! Adapt the filtered signing argument from OpenAI's Euclidean
Steinitz–Bergström formalization by including every terminal row in the
same family of slabs as the predictors. -/

open OAI OAI.EuclideanSteinitz.Filter OAI.GaussianAR
open OAI.GaussianTail Matrix
open scoped Pointwise

namespace KomlosSteinitz
noncomputable section

private def inputScale : ℝ := signingScale / 2

private lemma inputScale_pos : 0 < inputScale := half_pos signingScale_pos

/-- The terminal rows and normalized predictors each have a unit row and
column square budget. Halving the rows makes their union admissible. -/
private def combinedSlabs {ι κ J : Type*} (P : J → Matrix Unit κ ℝ)
    (A : Matrix ι κ ℝ) : (J ⊕ ι) → Matrix Unit κ ℝ
  | .inl j => fun u k => P j u k / 2
  | .inr i => fun _ k => A i k / 2

private lemma combinedSlabs_mass {ι κ J : Type*} [Fintype κ]
    (P : J → Matrix Unit κ ℝ) (A : Matrix ι κ ℝ)
    (hP : ∀ j, squareMass (P j) ≤ 1) (hA : ∀ i, ∑ k, A i k ^ 2 ≤ 1) :
    ∀ j, squareMass (combinedSlabs P A j) ≤ 1 := by
  rintro (j | i)
  · have h := hP j
    simp only [squareMass, Fintype.sum_unique, combinedSlabs, div_pow, ← Finset.sum_div] at *
    norm_num at *
    linarith
  · simp only [squareMass, Fintype.sum_unique, combinedSlabs, div_pow, ← Finset.sum_div]
    norm_num
    linarith [hA i]

private lemma combinedSlabs_column {ι κ J : Type*} [Fintype ι] [Fintype J]
    (P : J → Matrix Unit κ ℝ) (A : Matrix ι κ ℝ)
    (hP : ∀ k, ∑ j, P j () k ^ 2 ≤ 1) (hA : ∀ k, ∑ i, A i k ^ 2 ≤ 1) :
    ∀ k, ∑ j, combinedSlabs P A j () k ^ 2 ≤ 1 := by
  intro k
  simp only [Fintype.sum_sum_type, combinedSlabs, div_pow, ← Finset.sum_div]
  norm_num
  linarith [hP k, hA k]

private lemma halfRow_norm {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m : κ → ℝ) (x : EuclideanSpace ℝ κ) :
    ‖matrixMap (fun _ : Unit => fun k => m k / 2) x‖ = |rowMap m x| / 2 := by
  rw [rowMatrix_norm, rowMap_apply, rowMap_apply]
  simp only [dotProduct, div_mul_eq_mul_div, ← Finset.sum_div, abs_div]
  norm_num

private def prefixSum {n d : ℕ} (b : Fin n → Vec d) (ε : Fin n → ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), ε i • WithLp.toLp 2 (b i)

private lemma sum_take_ofFn {E : Type*} [AddCommMonoid E] {n : ℕ}
    (v : Fin n → E) (k : ℕ) :
    ((List.ofFn v).take k).sum =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), v i := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.ofFn_succ, List.take_succ_cons, List.sum_cons,
        Finset.sum_filter, Fin.sum_univ_succ, Fin.val_zero, Nat.zero_lt_succ,
        ite_true, Fin.val_succ, Nat.succ_lt_succ_iff]
      rw [ih, Finset.sum_filter]

private theorem filtered_signing {n d : ℕ} (hd : 0 < d) (b : Fin n → Vec d)
    (hb : ∀ i, vectorMass (b i) ≤ inputScale ^ 2) :
    ∃ ε : Fin n → ℝ, (∀ i, ε i = -1 ∨ ε i = 1) ∧
      (∀ k ≤ n, ‖prefixSum b ε k‖ ≤ 2 * bodyScale * stateRadius * Real.sqrt d) ∧
      (∀ j, |prefixSum b ε n j| ≤ 4 * bodyScale * slabRadius) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let R := initialMatrix (Fin d) (Fin n)
  let L := familySteps b
  let ps : Fin (n + 1) → List (Step (Fin d) (Fin d ⊕ Fin n)) := fun t => L.take t.val
  let A := run R L
  let P : Fin n → Matrix Unit (Fin d ⊕ Fin n) ℝ :=
    fun i _ k => familyPredictor b i k / inputScale
  let H := combinedSlabs P A
  let K := bodyScale • applicationDomain (fun t => run R (ps t)) H
  have hb' : ∀ i, vectorMass (b i) ≤ signingScale ^ 2 := fun i =>
    (hb i).trans (by unfold inputScale; nlinarith [sq_nonneg signingScale])
  have hlt : ∀ i, vectorMass (b i) < 1 := fun i =>
    (hb' i).trans_lt (by nlinarith [signingScale_pos, signingScale_lt_one])
  have hA : A * A.transpose = 1 :=
    run_coisometry initialMatrix_coisometry (familySteps_good hlt)
      (familySteps_fresh b) (familySteps_nodup b)
  have hrow (j : Fin d) : (∑ k, A j k ^ 2) ≤ 1 := by
    have h := congrArg (fun B : Matrix (Fin d) (Fin d) ℝ => B j j) hA
    simpa [Matrix.mul_apply, pow_two] using h.le
  have hProw (i : Fin n) : squareMass (P i) ≤ 1 := by
    simp only [squareMass, Fintype.sum_unique, P, div_pow, ← Finset.sum_div]
    exact (div_le_one (sq_pos_of_pos inputScale_pos)).mpr
      ((familyPredictor_mass hlt i).trans (hb i))
  have hPcol (k : Fin d ⊕ Fin n) : (∑ i, P i () k ^ 2) ≤ 1 := by
    simp only [P, div_pow, ← Finset.sum_div]
    exact (div_le_one (sq_pos_of_pos inputScale_pos)).mpr
      (familyPredictor_column hlt (sq_nonneg _) hb k)
  have hg : ShiftedSections.Good K := applicationDomain_good initialMatrix_coisometry
    (familySteps_good hlt) (familySteps_fresh b) (familySteps_nodup b) ps
    (fun t => List.take_prefix t.val L) H
    (combinedSlabs_mass _ _ hProw hrow)
    (combinedSlabs_column _ _ hPcol (coisometry_column hA))
  let m : Fin n → EuclideanSpace ℝ (Fin d ⊕ Fin n) →L[ℝ] ℝ :=
    fun i => rowMap (familyPredictor b i)
  have hm : ∀ i l : Fin n, i ≤ l → m i (EuclideanSpace.single (Sum.inr l) 1) = 0 := by
    intro i l hil
    rw [show m i = rowMap (familyPredictor b i) from rfl, rowMap_single,
      familyPredictor_future b i l hil]
  have hslab : ∀ x ∈ K, ∀ i, |m i x| < 1 / 4 := by
    intro x hx i
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
    have hh := hy.2 (Sum.inl i)
    change ‖matrixMap (fun _ : Unit => fun k =>
      (familyPredictor b i k / inputScale) / 2) y‖ < 2 * slabRadius at hh
    rw [halfRow_norm, rowMap_apply] at hh
    simp only [dotProduct, div_mul_eq_mul_div, ← Finset.sum_div, abs_div,
      abs_of_pos inputScale_pos] at hh
    have hp : |rowMap (familyPredictor b i) y| < (4 * slabRadius) * inputScale := by
      rw [rowMap_apply, dotProduct]
      have := (div_lt_iff₀ inputScale_pos).mp ((div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hh)
      nlinarith
    change |rowMap (familyPredictor b i) (bodyScale • y)| < _
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos bodyScale_pos]
    have hbound := mul_lt_mul_of_pos_left hp bodyScale_pos
    unfold inputScale at hbound
    nlinarith [signingScale_cancel]
  obtain ⟨ε, x, hε, hx, hxout, hxeq⟩ := ShiftedSections.adaptive_linear_equations
    (Sum.inr : Fin n → Fin d ⊕ Fin n) Sum.inr_injective m hm hg hslab
  have hx0 : ∀ i, x (Sum.inl i) = 0 := by
    intro i
    exact hxout (Sum.inl i) (fun j => Sum.inl_ne_inr)
  have hxeq' (i : Fin n) :
      x (Sum.inr i) = rowMap (rawRow (run R (L.take i.val)) (b i)) x + ε i := by
    have hh := hxeq i
    change x (Sum.inr i) = rowMap (familyPredictor b i) x + ε i at hh
    rwa [familyPredictor_form, noiseRow_eval _ _ hx0] at hh
  have hcancel (k : ℕ) : matrixMap (run R (L.take k)) x = prefixSum b ε k := by
    have hh := run_prefix_cancel (fun i => symmetricStep (b i) (Sum.inr i)) R x ε
      (fun _ => rfl) hxeq' k
    rw [initialMatrix_eval x hx0, zero_add, sum_take_ofFn] at hh
    exact hh
  refine ⟨ε, hε, ?_, ?_⟩
  · intro k hk
    rw [← hcancel k]
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
    have hh := hy.1.1 (⟨k, by omega⟩ : Fin (n + 1))
    change ‖matrixMap (run R (L.take k)) y‖ <
      2 * stateRadius * Real.sqrt (Fintype.card (Fin d)) at hh
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos bodyScale_pos]
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (mul_le_mul_of_nonneg_left hh.le bodyScale_pos.le)
  · intro j
    have hlen : L.length ≤ n := by simp [L, familySteps]
    rw [← hcancel n, List.take_of_length_le hlen]
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
    have hh := hy.2 (Sum.inr j)
    change ‖matrixMap (fun _ : Unit => fun k => A j k / 2) y‖ < 2 * slabRadius at hh
    rw [halfRow_norm, rowMap_apply] at hh
    change |(matrixMap A (bodyScale • y)) j| ≤ _
    rw [map_smul]
    change |bodyScale * (A j ⬝ᵥ y)| ≤ _
    rw [abs_mul, abs_of_pos bodyScale_pos]
    have h := mul_le_mul_of_nonneg_left (show |A j ⬝ᵥ y| ≤ 4 * slabRadius by linarith)
      bodyScale_pos.le
    rwa [← mul_assoc, mul_comm bodyScale 4] at h

private lemma signed_ofFn {n d : ℕ} (v : Fin n → Vec d) (ε : Fin n → ℝ)
    (hε : ∀ i, ε i = -1 ∨ ε i = 1) :
    signed Neg.neg (List.ofFn v) (List.ofFn (fun i => decide (ε i = -1))) =
      List.ofFn (fun i => ε i • v i) := by
  induction n with
  | zero => simp [signed]
  | succ n ih =>
    simp only [List.ofFn_succ, signed, ih _ _ (fun i => hε i.succ)]
    rcases hε 0 with h | h <;> norm_num [h]

private lemma prefixSum_scaled {n d : ℕ} (v : Fin n → Vec d) (ε : Fin n → ℝ) (k : ℕ) :
    prefixSum (fun i => scale inputScale (v i)) ε k =
      inputScale • WithLp.toLp 2 (((List.ofFn (fun i => ε i • v i)).take k).sum) := by
  rw [sum_take_ofFn, ← WithLp.coe_symm_linearEquiv 2 ℝ (Vec d),
    map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ε i • (inputScale • WithLp.toLp 2 (v i)) =
    inputScale • (ε i • WithLp.toLp 2 (v i))
  exact smul_comm _ _ _

theorem path_iff_prefix_sums {d : ℕ} (B : ℝ) (x : Vec d) (xs : List (Vec d)) :
    pathLE B x xs ↔ ∀ k ≤ xs.length, energy (x + (xs.take k).sum) ≤ B := by
  induction xs generalizing x with
  | nil => simp [pathLE]
  | cons y ys ih =>
    simp only [pathLE, ih]
    constructor
    · rintro ⟨hstart, htail⟩ (_ | k) hk
      · simpa using hstart
      · simpa [add_assoc] using htail k (by simpa using hk)
    · intro h
      refine ⟨by simpa using h 0 (by simp), fun k hk => ?_⟩
      simpa [add_assoc] using h (k + 1) (by simpa using hk)

private def signingConstant : ℝ :=
  max 1 (max (2 * bodyScale * stateRadius / inputScale) (4 * bodyScale * slabRadius / inputScale))

private lemma signingConstant_ge_one : 1 ≤ signingConstant := le_max_left _ _

/-- One signing satisfies the endpoint and prefix bounds simultaneously. -/
theorem simultaneous_signing : ∃ K : ℝ, 1 ≤ K ∧ UnitSigning K := by
  classical
  refine ⟨signingConstant, signingConstant_ge_one, ?_⟩
  intro d hd xs hv
  let v : Fin xs.length → Vec d := xs.get
  let b (i : Fin xs.length) := scale inputScale (v i)
  have hb (i : Fin xs.length) : vectorMass (b i) ≤ inputScale ^ 2 := by
    change energy (b i) ≤ _
    rw [energy_scale]
    exact (mul_le_mul_of_nonneg_left (hv (v i) (List.get_mem xs i)) (sq_nonneg _)).trans_eq
      (mul_one _)
  obtain ⟨ε, hε, hpath, hend⟩ := filtered_signing hd b hb
  let ys := List.ofFn (fun i => ε i • v i)
  have hsign : signed Neg.neg xs (List.ofFn (fun i => decide (ε i = -1))) = ys := by
    simpa [v, ys] using signed_ofFn v ε hε
  refine ⟨List.ofFn (fun i => decide (ε i = -1)), by simp, ?_⟩
  rw [hsign]
  have hlen : ys.length = xs.length := by simp [ys]
  have hC₁ : 2 * bodyScale * stateRadius / inputScale ≤ signingConstant :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hC₂ : 4 * bodyScale * slabRadius / inputScale ≤ signingConstant :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨?_, (path_iff_prefix_sums _ _ _).mpr ?_⟩
  · intro j
    have hj := hend j
    rw [prefixSum_scaled v, List.take_of_length_le (show ys.length ≤ xs.length by omega)] at hj
    change |inputScale * ys.sum j| ≤ 4 * bodyScale * slabRadius at hj
    rw [abs_mul, abs_of_pos inputScale_pos, mul_comm] at hj
    exact ((le_div_iff₀ inputScale_pos).mpr hj).trans hC₂
  · intro k hk
    have h := hpath k (hlen ▸ hk)
    rw [prefixSum_scaled v, norm_smul, Real.norm_eq_abs, abs_of_pos inputScale_pos] at h
    have hnorm : ‖WithLp.toLp 2 (ys.take k).sum‖ ≤ signingConstant * Real.sqrt d := by
      apply (div_le_iff₀ inputScale_pos).mp at hC₁
      apply le_of_mul_le_mul_left _ inputScale_pos
      calc
        inputScale * ‖WithLp.toLp 2 (ys.take k).sum‖ ≤
            2 * bodyScale * stateRadius * Real.sqrt d := h
        _ ≤ (signingConstant * inputScale) * Real.sqrt d :=
          mul_le_mul_of_nonneg_right hC₁ (Real.sqrt_nonneg _)
        _ = inputScale * (signingConstant * Real.sqrt d) := by ring
    have hs := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hs
    simpa only [zero_add, energy] using hs

end
end KomlosSteinitz
