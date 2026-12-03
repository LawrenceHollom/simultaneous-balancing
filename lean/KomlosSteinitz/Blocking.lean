import KomlosSteinitz.VectorWalk
set_option maxHeartbeats 1000000

/-! Partition into consecutive low-energy blocks, then flip each entire block.
This is the finite combinatorial content of Section 1 of the PDF. -/
namespace KomlosSteinitz
noncomputable section

variable {d : ℕ}

/-- Close the current block when it reaches m/2, before adding the next
vector. The final block is allowed to be empty. This harmless variant of
 the greedy partition ensures all closed blocks have energy at least m/2. -/
def pack (m : ℝ) : List (Vec d) → List (Vec d) → List (List (Vec d))
  | cur, [] => [cur]
  | cur, x :: xs => if m/2 ≤ mass cur then cur :: pack m [x] xs
                    else pack m (cur ++ [x]) xs

theorem pack_flatten (m : ℝ) (cur xs : List (Vec d)) :
    (pack m cur xs).flatten = cur ++ xs := by
  induction xs generalizing cur with
  | nil => simp [pack]
  | cons x xs ih =>
    by_cases h : m/2 ≤ mass cur
    · simp [pack, h, ih]
    · simp [pack, h, ih, List.append_assoc]

theorem pack_bounds (m : ℝ) (hm : 0 ≤ m) (cur xs : List (Vec d))
    (hc : mass cur ≤ m) (hx : ∀ x ∈ xs, energy x ≤ m/2) :
    ∀ b ∈ pack m cur xs, mass b ≤ m := by
  induction xs generalizing cur with
  | nil => simpa [pack] using hc
  | cons x xs ih =>
    have he := hx x (by simp)
    have ht : ∀ y ∈ xs, energy y ≤ m/2 := fun y hy => hx y (by simp [hy])
    by_cases h : m/2 ≤ mass cur
    · have hsingle : mass [x] ≤ m := by simp [mass]; linarith
      have hh := ih [x] hsingle ht
      intro b hb
      simp only [pack, if_pos h, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hc
      · exact hh b hb
    · have happ : mass (cur ++ [x]) ≤ m := by
        rw [mass_append]; simp [mass]; linarith
      simpa only [pack, if_neg h] using ih (cur ++ [x]) happ ht

theorem pack_count (m : ℝ) (hm : 0 < m) (cur xs : List (Vec d)) :
    ((pack m cur xs).length : ℝ) ≤ 1 + 2*(mass cur + mass xs)/m := by
  induction xs generalizing cur with
  | nil =>
    simp only [pack, List.length_cons, List.length_nil, mass, add_zero]
    have hh : 0 ≤ 2*mass cur/m := div_nonneg (mul_nonneg (by norm_num) (mass_nonneg cur)) hm.le
    linarith
  | cons x xs ih =>
    by_cases h : m/2 ≤ mass cur
    · have hi := ih [x]
      simp only [pack, if_pos h, List.length_cons, Nat.cast_succ, mass, add_zero] at *
      have hc : 1 ≤ 2*mass cur/m := by
        apply (le_div_iff₀ hm).2
        linarith
      calc
        ((pack m [x] xs).length : ℝ) + 1 ≤
            (1 + 2*(energy x + mass xs)/m) + 1 := by linarith
        _ ≤ 1 + 2*(mass cur + (energy x + mass xs))/m := by
          have hsplit : 2*(mass cur + (energy x + mass xs))/m =
              2*mass cur/m + 2*(energy x+mass xs)/m := by ring
          rw [hsplit]
          linarith
    · have hi := ih (cur ++ [x])
      simpa [pack, h, mass_append, mass, add_assoc] using hi

theorem local_under_flips {B : ℝ} (bs : List (List (Vec d))) (flags : List Bool)
    (h : allLocal (pathLE B 0) bs) :
    allLocal (pathLE B 0) (signed flipBlock bs flags) := by
  induction bs generalizing flags with
  | nil => trivial
  | cons b bs ih =>
    cases flags with
    | nil => exact h
    | cons f fs =>
      cases f
      · exact ⟨h.1, ih fs h.2⟩
      · refine ⟨?_, ih fs h.2⟩
        have hp := (path_neg B (0 : Vec d) b).2 h.1
        simpa [flipBlock] using hp

theorem local_end_energy {B : ℝ} (bs : List (List (Vec d)))
    (h : allLocal (pathLE B 0) bs) : ∀ x ∈ bs.map List.sum, energy x ≤ B := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    intro x hx
    simp only [List.map_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simpa using path_end h.1
    · exact ih h.2 x hx

/-- Bound all intermediate prefixes, given the block-boundary walk and
internal walks. The factor 2 uses a squared triangle inequality. -/
theorem combine_paths {A B : ℝ} (x : Vec d) (bs : List (List (Vec d)))
    (hA : pathLE A x (bs.map List.sum)) (hB : allLocal (pathLE B 0) bs)
    (hB0 : 0 ≤ B) : pathLE (2*(A+B)) x bs.flatten := by
  induction bs generalizing x with
  | nil =>
    have hx : energy x ≤ A := path_start hA
    have he := energy_nonneg x
    simp only [List.flatten_nil, pathLE]
    linarith
  | cons b bs ih =>
    rw [List.flatten_cons, path_append]
    refine ⟨?_, ih (x+b.sum) hA.2 hB.2⟩
    simpa using path_translate hA.1 hB.1

/-- For every successful internal realization, a suitable word of block
flips simultaneously balances the endpoint and the entire walk. -/
theorem good_block_word {K t s : ℝ} (hK : UnitSigning K) (hK1 : 1 ≤ K)
    (hd : 0 < d) (ht : 0 < t) (hs : 0 < s) (hscale : s*K = t/4)
    (bs : List (List (Vec d))) (hlocal : allLocal (pathLE (s^2) 0) bs) :
    ∃ flags : List Bool, flags.length = bs.length ∧
      good t t (signed flipBlock bs flags).flatten := by
  have hmass := local_end_energy bs hlocal
  obtain ⟨flags, hl, hend, hpath⟩ := scaled_signing hK hd (bs.map List.sum) s hs hmass
  have hmap : (signed flipBlock bs flags).map List.sum =
      signed Neg.neg (bs.map List.sum) flags :=
    signed_map flipBlock Neg.neg List.sum (fun b => sum_neg_map b) bs flags
  rw [← hmap] at hend hpath
  have hloc := local_under_flips bs flags hlocal
  have hp := combine_paths 0 (signed flipBlock bs flags) hpath hloc (sq_nonneg s)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have hst : s ≤ t/4 := by
    have hh : 0 ≤ s*(K-1) := mul_nonneg hs.le (by linarith)
    nlinarith
  have hs2 : s^2 ≤ t^2/16 := by nlinarith [mul_nonneg (sub_nonneg.mpr hst) (show 0 ≤ t/4+s by positivity)]
  have hd2 : s^2 ≤ (t^2/16)*(d : ℝ) := by
    exact hs2.trans (by nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hd1)])
  have hA : s^2*(K^2*(d : ℝ)) = (t^2/16)*(d : ℝ) := by
    have hh : (s*K)^2 = (t/4)^2 := congrArg (fun z : ℝ => z^2) hscale
    rw [show s^2*(K^2*(d : ℝ)) = (s*K)^2*(d : ℝ) by ring, hh]
    ring
  refine ⟨flags, by simpa using hl, ?_, ?_⟩
  · intro j
    have hj := hend j
    rw [← sum_flatten, hscale] at hj
    linarith
  · apply path_mono _ hp
    rw [hA]
    nlinarith [hd2, mul_nonneg (sq_nonneg t) (show 0 ≤ (d : ℝ) by positivity)]

/-- Exact averaging over all internal masks and all whole-block flips.
This is the counting step; it needs the simultaneous deterministic lemma,
not separate endpoint and prefix existence statements. -/
theorem block_probability {K t m s : ℝ} (hK : UnitSigning K) (hK1 : 1 ≤ K)
    (hd : 0 < d) (ht : 0 < t) (hm : 0 < m) (hs : 0 < s)
    (hsq : s^2 = 4*m) (hscale : s*K = t/4)
    (bs : List (List (Vec d))) (hblocks : ∀ b ∈ bs, mass b ≤ m) :
    (3/8 : ℝ)^bs.length ≤ probability t t bs.flatten := by
  let P : List (Vec d) → Prop := pathLE (s^2) 0
  let F : List (List (Vec d)) → ℝ := fun ys => ind (good t t ys.flatten)
  have hloc : ∀ b ∈ bs, (3/4 : ℝ) ≤ avg Neg.neg b (fun y => ind (P y)) := by
    intro b hb
    have hh := maximal_good (s^2) (sq_nonneg s) b
    have h := hblocks b hb
    change (3/4 : ℝ) ≤ avg Neg.neg b (fun y => ind (pathLE (s^2) 0 y))
    rw [hsq] at hh ⊢
    by_contra! hbad
    have hn := mul_pos hm (sub_pos.mpr hbad)
    nlinarith
  have hprod := bavg_local bs P (3/4) (by norm_num) hloc
  have hpow : 0 < (2 : ℝ)^bs.length := by positivity
  have hmix : bavg bs (fun ys => (2 : ℝ)^bs.length * avg flipBlock ys F) =
      (2 : ℝ)^bs.length * probability t t bs.flatten := by
    rw [bavg_mul, bavg_mix (fun x : Vec d => neg_neg x)]
    exact congrArg (fun z : ℝ => (2 : ℝ)^bs.length * z)
      (bavg_flatten bs (fun ys => ind (good t t ys)))
  have hpoint : ∀ ys : List (List (Vec d)), ys.length = bs.length →
      ind (allLocal P ys) ≤ (2 : ℝ)^bs.length * avg flipBlock ys F := by
    intro ys hlen
    by_cases hg : allLocal P ys
    · obtain ⟨flags, hf, hgood⟩ := good_block_word hK hK1 hd ht hs hscale ys hg
      have hw := avg_ge_word flipBlock ys flags hf F (fun zs => ind_nonneg _)
      simpa [F, hgood, ind, hg, hlen] using hw
    · have hnon := avg_nonneg flipBlock ys F (fun zs => ind_nonneg _)
      simpa [ind, hg] using mul_nonneg hpow.le hnon
  have hc := bavg_mono_len bs (fun ys => ind (allLocal P ys))
      (fun ys => (2 : ℝ)^bs.length * avg flipBlock ys F) hpoint
  rw [hmix] at hc
  have h := hprod.trans hc
  have hh : (2 : ℝ)^bs.length * (3/8 : ℝ)^bs.length ≤
      (2 : ℝ)^bs.length * probability t t bs.flatten := by
    calc
      (2 : ℝ)^bs.length * (3/8 : ℝ)^bs.length = (3/4 : ℝ)^bs.length := by
        rw [← mul_pow]; norm_num
      _ ≤ _ := h
  by_contra! hbad
  have hlt := mul_lt_mul_of_pos_left hbad hpow
  exact (not_lt_of_ge hh) hlt

end
end KomlosSteinitz
