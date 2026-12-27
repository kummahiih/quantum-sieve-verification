import Upgrade.Circle
/-! Close the angular hypotheses of the empty-arc obstruction. -/
noncomputable section
namespace QS

open SupportPrice Real SupportFourier

lemma arc_cos {δ θ : ℝ} (hd : 0 ≤ δ) (left : δ < θ) (right : δ < 2*π-θ) :
    Real.cos θ < Real.cos δ := by
  by_cases h : θ ≤ π
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi hd h left
  · rw [← Real.cos_two_pi_sub θ]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hd (by linarith) right

lemma outer_cos {L B : ℕ} (hL : 0 < L) (d : ℤ)
    (lo : 30*(L : ℤ) < 2*(2*(B : ℤ)+1)*d)
    (hi : 30*(L : ℤ) < 2*(2*(B : ℤ)+1)*(30*L-d)) :
    Real.cos (2*π*d/(30*L)) < Real.cos (π/(2*B+1)) := by
  have hn : (0 : ℝ) < 30*L := by positivity
  have hw : (0 : ℝ) < 2*B+1 := by positivity
  have angle (t : ℝ) (ht : 30*(L : ℝ) < 2*(2*(B : ℝ)+1)*t) :
      π/(2*B+1) < 2*π*t/(30*L) := by
    rw [div_lt_div_iff₀ hw hn]
    linarith [mul_lt_mul_of_pos_left ht Real.pi_pos]
  apply arc_cos (by positivity)
  · apply angle
    exact_mod_cast lo
  · rw [show 2*π - 2*π*d/(30*L) = 2*π*(30*L-d)/(30*L) by field_simp]
    apply angle
    exact_mod_cast hi

lemma phase_pair (x : ℝ) : phase x + phase (-x) = ↑(2 * Real.cos x) := by
  apply Complex.ext <;> simp only [phase, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_neg, Real.sin_neg, two_mul, add_neg_cancel]

def endpoint {L B : ℕ} (hL : 0 < L) (hB : 0 < B) : Endpoint (circle L hL) B where
  u := phase (π/(2*B+1))
  v := phase (-(π/(2*B+1)))
  inv := by rw [← phase_add, add_neg_cancel]; simp [phase]
  distinct := by
    have big : (1 : ℝ) < 2*B+1 := by exact_mod_cast (show 1 < 2*B+1 by omega)
    have h := Real.sin_pos_of_pos_of_lt_pi (show 0 < π/(2*B+1) by positivity)
      (div_lt_self Real.pi_pos big)
    intro eq
    have e := congrArg Complex.im eq
    simp only [phase, Complex.exp_ofReal_mul_I_im, Real.sin_neg] at e
    linarith
  root := by
    rw [phase, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul]
    rw [show ((2*B+1 : ℕ) : ℝ)*(π/(2*B+1)) = π by push_cast; field_simp]
    exact Complex.exp_pi_mul_I
  forward := phase_conj _
  backward := by rw [show bar.map = starRingEnd ℂ from rfl, phase_conj, neg_neg]
  outside := by
    intro d lo hi
    have h := outer_cos hL d lo hi
    change ray.mem (_ - (chi L d + chi L (-d))) ∧ chi L d + chi L (-d) ≠ _
    rw [chi, chi, Int.cast_neg, mul_neg, neg_div, phase_pair, phase_pair]
    constructor
    · change (_ : ℂ).im = 0 ∧ 0 ≤ (_ : ℂ).re
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.sub_re, Complex.ofReal_re]
      constructor <;> linarith
    · rw [Ne, Complex.ofReal_inj]
      linarith

variable {L B A : ℕ} {U V : ℤ → ℂ}

/-- The two consequences in §14 hold even without restricting the upper
position radius. The mask inclusions and normalization are in Tests. -/
theorem compulsory_phase_overlap (hL : 0 < L) (hB : 1 ≤ B) (hA : 7 ≤ A)
    (t : Tests (circle L hL) A B U V) (short : L < 4*B+2) :
    ∃ d : ℤ, -2*B ≤ d ∧ d ≤ 2*B ∧ d ≠ 0 ∧
      cross (30*L) (chi L 1) bar.map U U 0 d = cross (30*L) (chi L 1) bar.map V V 0 d ∧
      cross (30*L) (chi L 1) bar.map V V 0 d ≠ 0 :=
  raw_compulsory_overlap (circle L hL) (endpoint hL hB) A hA hL (by omega) U V t

/-- B = 0 is included via the separate one-period obstruction. -/
theorem orthogonal_lower_bound (hL : 0 < L) (hA : 7 ≤ A)
    (t : Tests (circle L hL) A B U V)
    (zero : ∀ d : ℤ, -2*B ≤ d → d ≤ 2*B → d ≠ 0 →
      cross (30*L) (chi L 1) bar.map V V 0 d = 0) : 4*B+2 ≤ L := by
  by_cases b : B = 0
  · subst B
    exact zero_phase_bound _ A hA hL U V t
  by_contra! h
  obtain ⟨d,l,r,n,_,ne⟩ := compulsory_phase_overlap hL (by omega) hA t h
  exact ne (zero d l r n)

/-- §3, without assuming any nonzero transform coefficient. -/
theorem full_lower_bound (hL : 0 < L) (hA : 1 ≤ A)
    (t : Tests (circle L hL) A B U V) (u : U 3 ≠ 0) (v : V 5 ≠ 0) : 4*B+2 ≤ L := by
  have e := full_lower L B _ bar.map U V hL (primitive_root (circle L hL))
    (conjugate_zero bar) t.leftMask t.rightMask u v (fun d => t.mixed 2 d (by omega) (by omega))
  omega

end QS
