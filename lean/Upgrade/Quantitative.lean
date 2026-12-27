import Upgrade.Minima

/-! Equation (10). A double sum expresses the weighted sine polynomial
test in terms of actual phase moments. The upper bound on this test
is pointwise on the occupied sites. The lower bound comes from the
exact sine recurrence and two finite Cauchy estimates. -/

noncomputable section
namespace QS.Quantitative

open Finset Real SupportPrice SupportFourier SupportObstruction Weyl
open scoped ComplexConjugate

variable {n A B L : ℕ} {a : ℕ → ℝ} {M : ℤ → ℝ} {c ρ θ : ℝ} {U V : ℤ → ℂ}

def quad (n : ℕ) (a : ℕ → ℝ) (M : ℤ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range n, a (i+1)*a (j+1)*M (i+k-(j:ℤ))

def pulse (d : ℤ) : ℝ := if d = 0 then 1 else 0
def energy (n : ℕ) (a : ℕ → ℝ) := ∑ i ∈ range n, a (i+1)^2

theorem pulse_quad (ha : a (n+1) = 0) {k : ℕ} (hk : k ≤ 1) :
    quad n a pulse k = ∑ i ∈ range n, a (i+1)*a (i+k+1) := by
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  have iff0 (j : ℕ) : (i:ℤ)+k-j = 0 ↔ i+k = j := by omega
  simp only [pulse, iff0, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
  split
  · rfl
  · rw [show i+k = n by omega, ha, mul_zero]

theorem telescope (a : ℕ → ℝ) (c : ℝ) (start : a 0 = 0)
    (recurr : ∀ i, a i + a (i+2) = 2*c*a (i+1)) (n : ℕ) :
    2*(∑ i ∈ range n, a (i+1)*a (i+2)) =
      2*c * energy n a + a n*a (n+1) := by
  unfold energy
  induction n with
  | zero => simp [start]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, mul_add 2, ih]
    have := congrArg (fun z => z * a (n+1)) (recurr n)
    linarith

theorem quad_error {k : ℕ} (hk : k ≤ 1) (hm : ∀ d : ℤ, -(n:ℤ) ≤ d → d ≤ n → |M d - pulse d| ≤ ρ)
    (hp : 0 ≤ ρ) (pos : ∀ i < n, 0 ≤ a (i+1)) :
    |quad n a M k - quad n a pulse k| ≤ ρ * n * energy n a := by
  have cs : (∑ i ∈ range n, a (i+1))^2 ≤ n * energy n a := by
    simpa [energy] using sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ)) (fun i => a (i+1))
  refine le_trans ?_ (show ρ * (∑ i ∈ range n, a (i+1))^2 ≤ ρ * n * energy n a by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left cs hp)
  unfold quad
  rw [← sum_sub_distrib, sq, sum_mul_sum, Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i hi
  rw [← sum_sub_distrib, Finset.mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro j hj
  have i' := mem_range.mp hi
  have j' := mem_range.mp hj
  have pp := mul_nonneg (pos i i') (pos j j')
  rw [← mul_sub, abs_mul, abs_of_nonneg pp, mul_comm ρ]
  exact mul_le_mul_of_nonneg_left (hm _ (by omega) (by omega)) pp

theorem scalar_estimate {b E x y : ℝ} (px : |x - E| ≤ b)
    (py : |y - θ*E| ≤ b) (test : y ≤ c*x) (ac : |c| ≤ 1) :
    (θ-c)*E ≤ 2*b := by
  have step : |c*(x-E)| ≤ b := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ac).trans px
  linarith [(abs_le.mp step).2, (abs_le.mp py).1]

theorem estimate (hn : 0 < n) (hp : 0 ≤ ρ)
    (hm : ∀ d : ℤ, -(n:ℤ) ≤ d → d ≤ n → |M d - pulse d| ≤ ρ)
    (test : quad n a M 1 ≤ c * quad n a M 0) (ac : |c| ≤ 1)
    (pos : ∀ i < n, 0 < a (i+1)) (start : a 0 = 0) (stop : a (n+1) = 0)
    (recurr : ∀ i, a i + a (i+2) = 2*θ*a (i+1)) :
    (θ-c)/(2*n) ≤ ρ := by
  have e0 : quad n a pulse 0 = energy n a := by
    rw [pulse_quad stop (by decide)]
    simp [energy, sq]
  have e1 : quad n a pulse 1 = θ * energy n a := by
    rw [pulse_quad stop (by decide)]
    have r := telescope a θ start recurr n
    rw [stop, mul_zero] at r
    linarith
  have err (k : ℕ) (hk : k ≤ 1) :=
    quad_error (a:=a) hk hm hp (fun i hi => (pos i hi).le)
  have ex := err 0 (by decide)
  have ey := err 1 (by decide)
  rw [e0] at ex
  rw [e1] at ey
  have bound := scalar_estimate ex ey test ac
  have ep : 0 < energy n a :=
    Finset.sum_pos (fun i hi => pow_pos (pos i (mem_range.mp hi)) 2)
      ⟨0,mem_range.mpr hn⟩
  apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)*n)).mpr
  apply (mul_le_mul_iff_left₀ ep).mp
  linarith

def node (L : ℕ) (y d : ℤ) := chi L (y*d)

theorem node_add (hL : 0 < L) (y i j : ℤ) :
    node L y (i+j) = node L y i * node L y j := by
  unfold node
  rw [mul_add]
  exact (circle L hL).add _ _

theorem node_conj (hL : 0 < L) (y i : ℤ) :
    conj (node L y i) = node L y (-i) := by
  unfold node
  rw [mul_neg]
  exact (circle L hL).conj _

def trig (L n : ℕ) (a : ℕ → ℝ) (y : ℤ) :=
  ∑ i ∈ range n, (a (i+1) : ℂ) * node L y i

theorem node_form (hL : 0 < L) (n k : ℕ) (a : ℕ → ℝ) (y : ℤ) :
    quad n a (fun d => (node L y d).re) k =
      (node L y k).re * Complex.normSq (trig L n a y) := by
  have eq : node L y k * (trig L n a y * conj (trig L n a y)) =
      ∑ i ∈ range n, ∑ j ∈ range n,
        ((a (i+1)*a (j+1) : ℝ):ℂ) * node L y (i+k-(j:ℤ)) := by
    unfold trig
    rw [map_sum, sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, Complex.conj_ofReal, node_conj hL, sub_eq_add_neg, node_add hL,
      node_add hL, Complex.ofReal_mul]
    ring
  rw [Complex.mul_conj] at eq
  have r := congrArg Complex.re eq
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    mul_zero, sub_zero] at r
  exact r.symm

def wt (U : ℤ → ℂ) (i : ℕ) : ℝ := Complex.normSq (U i)

def momentR (L : ℕ) (U : ℤ → ℂ) (x d : ℤ) : ℝ :=
  ∑ i ∈ range (30*L), wt U i * (node L (i-x) d).re

theorem average_quad (L n k : ℕ) (a : ℕ → ℝ) (U : ℤ → ℂ) (x : ℤ) :
    quad n a (momentR L U x) k =
      ∑ t ∈ range (30*L), wt U t * quad n a (fun d => (node L (t-x) d).re) k := by
  unfold quad momentR
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := range (30*L))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem average_test (hL : 0 < L) (n : ℕ) (a : ℕ → ℝ) (x : ℤ)
    (bound : ∀ i : ℕ, U i ≠ 0 → (node L (i-x) 1).re ≤ c) :
    quad n a (momentR L U x) 1 ≤ c * quad n a (momentR L U x) 0 := by
  rw [average_quad, average_quad, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [node_form hL, node_form hL, Nat.cast_zero, Nat.cast_one, show node L (i-x) 0 = 1 by
    rw [node, mul_zero]; exact (circle L hL).zero, Complex.one_re, one_mul]
  by_cases h : U i = 0
  · simp [wt,h]
  rw [mul_left_comm c]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (bound i h)
    (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)

theorem real_moment (hL : 0 < L) (U : ℤ → ℂ) (x d : ℤ) :
    momentR L U x d = (chi L (-x*d) * cross (30*L) (chi L 1) bar.map U U 0 d).re := by
  rw [cross, Weyl.total_sum, Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  have split : (i-x)*d = -x*d + d*i := by ring
  rw [node, split, show ∀ a b, chi L (a+b) = chi L a * chi L b from (circle L hL).add,
    add_zero, show bar.map = starRingEnd ℂ from rfl, Complex.mul_conj, chi_pow hL,
    mul_left_comm, Complex.mul_re (↑(Complex.normSq (U ↑i))), Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

theorem real_moment_le (hL : 0 < L) (U : ℤ → ℂ) (x d : ℤ) :
    |momentR L U x d| ≤ ‖cross (30*L) (chi L 1) bar.map U U 0 d‖ := by
  rw [real_moment hL]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Full.norm_chi, one_mul]

theorem real_moment_neg (hL : 0 < L) (U : ℤ → ℂ) (x d : ℤ) :
    momentR L U x (-d) = momentR L U x d := by
  unfold momentR
  simp only [← node_conj hL, Complex.conj_re]

theorem real_moment_zero (hL : 0 < L) (U : ℤ → ℂ) (x : ℤ)
    (norm : cross (30*L) (chi L 1) bar.map U U 0 0 = 1) :
    momentR L U x 0 = 1 := by
  have z : chi L 0 = 1 := (circle L hL).zero
  rw [real_moment hL, norm, mul_zero, z, one_mul, Complex.one_re]

def Bounded (L n : ℕ) (U : ℤ → ℂ) (ρ : ℝ) :=
  ∀ d : ℤ, 1 ≤ d → d ≤ n → ‖cross (30*L) (chi L 1) bar.map U U 0 d‖ ≤ ρ

theorem pulse_bound (hL : 0 < L) (x : ℤ)
    (norm : cross (30*L) (chi L 1) bar.map U U 0 0 = 1) (hp : 0 ≤ ρ)
    (b : Bounded L n U ρ) (d : ℤ) (lo : -(n:ℤ) ≤ d) (hi : d ≤ n) :
    |momentR L U x d - pulse d| ≤ ρ := by
  by_cases z : d = 0
  · subst d
    simpa [pulse, real_moment_zero hL U x norm] using hp
  rw [pulse, ite_eq_right z, sub_zero]
  by_cases pos : 0 < d
  · exact (real_moment_le hL U x d).trans (b d (by omega) hi)
  rw [← real_moment_neg hL]
  exact (real_moment_le hL U x (-d)).trans (b _ (by omega) (by omega))

def row (n j : ℕ) := Real.sin (j*(π/(n+1)))

theorem recurrence (n j : ℕ) :
    row n j + row n (j+2) = 2*Real.cos (π/(n+1))*row n (j+1) := by
  unfold row
  let δ : ℝ := π / (n+1)
  have e := Real.sin_add_sin (j*δ) (((j+2:ℕ):ℝ)*δ)
  rw [show (j*δ + ((j+2:ℕ):ℝ)*δ)/2 = ((j+1:ℕ):ℝ)*δ by push_cast; ring,
    show (j*δ - ((j+2:ℕ):ℝ)*δ)/2 = -δ by push_cast; ring, Real.cos_neg] at e
  rw [e]
  unfold δ
  ring

theorem sine_estimate (hL : 0 < L) (hn : 0 < n) (hp : 0 ≤ ρ) (x : ℤ)
    (norm : cross (30*L) (chi L 1) bar.map U U 0 0 = 1)
    (b : Bounded L n U ρ)
    (bound : ∀ i : ℕ, U i ≠ 0 → (node L (i-x) 1).re ≤ Real.cos (2*π/L)) :
    (Real.cos (π/(n+1)) - Real.cos (2*π/L))/(2*n) ≤ ρ := by
  refine estimate hn hp (pulse_bound hL x norm hp b) (average_test hL n (row n) x bound)
    (Real.abs_cos_le_one _) ?_ ?_ ?_ (recurrence n)
  · intro i hi
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), mul_comm π]
    apply mul_lt_mul_of_pos_right _ Real.pi_pos
    exact_mod_cast (show i+1 < n+1 by omega)
  · simp [row]
  · unfold row
    rw [Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity), Real.sin_pi]

theorem arc_bound (hL : 0 < L) (d : ℤ) (lo : 30 ≤ d) (hi : 30 ≤ 30*(L:ℤ)-d) :
    (chi L d).re ≤ Real.cos (2*π/L) := by
  rw [chi, QS.phase, Complex.exp_ofReal_mul_I_re]
  have low : 2*π/L ≤ 2*π*d/(30*L) := by
    have d' : (30:ℝ) ≤ d := by exact_mod_cast lo
    rw [show 2*π/L = 2*π*30/(30*L) by field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left d' (by positivity)) (by positivity)
  have high : 2*π/L ≤ 2*π - 2*π*d/(30*L) := by
    have d' : (30:ℝ) ≤ 30*L-d := by exact_mod_cast hi
    rw [show 2*π/L = 2*π*30/(30*L) by field_simp,
      show 2*π - 2*π*d/(30*L) = 2*π*(30*L-d)/(30*L) by field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left d' (by positivity)) (by positivity)
  by_cases h : 2*π*d/(30*L) ≤ π
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h low
  · rw [← Real.cos_two_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) high

theorem large_gap (hL : 0 < L) (hn : 0 < n) (hp : 0 ≤ ρ)
    (per : Periodic L U) (norm : cross (30*L) (chi L 1) bar.map U U 0 0 = 1)
    (b : Bounded L n U ρ) (absent : ¬Mesh (support U)) :
    (Real.cos (π/(n+1)) - Real.cos (2*π/L))/(2*n) ≤ ρ := by
  unfold Mesh at absent
  push Not at absent
  obtain ⟨t, empty⟩ := absent
  let x := t+30
  apply sine_estimate hL hn hp x norm b
  intro i hi
  rw [node, mul_one]
  let d := ((i:ℤ)-x) % (30*(L:ℤ))
  have red : chi L d = chi L ((i:ℤ)-x) := reduced (circle L hL) _
  rw [← red]
  let k := -(((i:ℤ)-x)/(30*(L:ℤ)))
  have eq : d = i + k*(30*L:ℕ) - x := by
    have e := Int.emod_add_ediv_mul ((i:ℤ)-x) (30*(L:ℤ))
    rw [show (↑(30*L:ℕ):ℤ) = 30*(L:ℤ) by omega]
    unfold k d
    rw [neg_mul]
    omega
  have dlo : 0 ≤ d := Int.emod_nonneg _ (by omega)
  have dhi : d < 30*(L:ℤ) := Int.emod_lt_of_pos _ (by omega)
  have ei (m : ℤ) := empty (i+m*(30*L:ℕ)) (by unfold support; rw [per]; exact hi)
  have lo := ei k
  have high := ei (k-1)
  rw [sub_mul, one_mul] at high
  apply arc_bound hL <;> unfold x at eq <;> omega

/-- Center the two possible residues at the midpoint of the longer
arc, so both real parts equal −sin(π/18). -/
theorem chord_phase (hL : 0 < L) (k x i : ℤ) (period : 30*(L:ℤ) = 90*k)
    (site : (i-x)%90 = 0 ∨ (i-x)%90 = 50) :
    (node L (i-(x+25)) k).re = -Real.sin (π/18) := by
  have kpos : 0 < k := by omega
  have kp : (0:ℝ) < k := by exact_mod_cast kpos
  have eq : (30:ℝ)*L = 90*k := by exact_mod_cast period
  have at25 : (node L 25 k).re = -Real.sin (π/18) := by
    rw [node,chi,QS.phase,Complex.exp_ofReal_mul_I_re]
    push_cast
    rw [eq, show 2*π*(25*(k:ℝ))/(90*k) = π/2 + π/18 by field_simp; ring,
      Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  have shift (a b : ℤ) (h : (a-b)%90 = 0) : node L a k = node L b k := by
    rw [node,node,chi_primitive hL,period,← Int.dvd_iff_emod_eq_zero,← sub_mul]
    exact mul_dvd_mul_right (Int.dvd_of_emod_eq_zero h) k
  rcases site with left|right
  · rw [shift _ (-25) (by omega), show node L (-25) k = conj (node L 25 k) by
      rw [node_conj hL, node, node, neg_mul, mul_neg], Complex.conj_re, at25]
  · rw [shift _ 25 (by omega), at25]

theorem chord (hL : 0 < L) (short : L < 2*(2*B+1))
    (layout : Layout (support U) (support V)) (mu : Mesh (support U)) (mv : Mesh (support V))
    (per : Periodic L V) (norm : cross (30*L) (chi L 1) bar.map V V 0 0 = 1)
    (b : Bounded L (2*B) V ρ) : Real.sin (π/18) ≤ ρ ∧ 3 ∣ L := by
  have step (i : ℤ) (hi : support V i) : support V (i+30*L) := by
    rw [show i+30*(L:ℤ) = i+1*(30*L:ℕ) by omega]
    unfold support
    rw [per]
    exact hi
  obtain ⟨k,x,hk,hb,reg,sites⟩ := periodic_pattern layout mu mv L B (by omega) (by omega) step
  have eq : momentR L V (x+25) k = -Real.sin (π/18) * momentR L V (x+25) 0 := by
    unfold momentR
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases vi : V i = 0
    · simp [wt,vi]
    rw [chord_phase hL k x i reg (sites _ (by omega) vi),
      show node L ((i:ℤ)-(x+25)) 0 = 1 by rw [node,mul_zero]; exact (circle L hL).zero,
      Complex.one_re]
    ring
  rw [real_moment_zero hL V _ norm, mul_one] at eq
  have h := (real_moment_le hL V (x+25) k).trans (b k hk (by omega))
  rw [eq,abs_neg] at h
  exact ⟨(le_abs_self _).trans h, by omega⟩

def gapTerm (L B : ℕ) :=
  (Real.cos (π/((2*B:ℕ)+1)) - Real.cos (2*π/L))/(2*(2*B:ℕ))

def lower (L B : ℕ) := min (Real.sin (π/18)) (gapTerm L B)

theorem lower_pos (hB : 1 ≤ B) (hl : 5 ≤ L) (short : L < 4*B+2) :
    0 < lower L B := by
  have cmp : (L:ℝ) < 2*((2*B:ℕ)+1) := by
    exact_mod_cast (show L < 2*(2*B+1) by omega)
  have size : (2:ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
  have lt : π / ((2*B:ℕ)+1) < 2*π/L := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_lt_mul_of_pos_left cmp Real.pi_pos]
  have hi : 2*π/L ≤ π := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left size Real.pi_pos.le]
  exact lt_min (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
    (div_pos (sub_pos.mpr (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hi lt))
      (by positivity))

theorem alternatives (hL : 0 < L) (hB : 1 ≤ B) (ha : 7 ≤ A)
    (short : L < 4*B+2) (t : Tests (circle L hL) A B U V)
    (b : Bounded L (2*B) V ρ) :
    gapTerm L B ≤ ρ ∨ (Real.sin (π/18) ≤ ρ ∧ 3 ∣ L) := by
  have nv : cross (30*L) (chi L 1) bar.map V V 0 0 = 1 :=
    (t.matchDiag 0 0 (by omega) (by omega) (by omega) (by omega)).symm.trans t.norm
  have hp := (norm_nonneg _).trans (b 1 (by omega) (by omega))
  have hn : 0 < 2*B := by omega
  by_cases mu : Mesh (support U)
  · by_cases mv : Mesh (support V)
    · have layout := layout_of_tests (B:=B) (circle L hL) A ha hL (by omega) U V
        t.leftPeriod t.rightPeriod t.leftMask t.rightMask t.mixed
        (fun d => t.matchDiag 10 d (by omega) (by omega))
      exact .inr (chord hL (by omega) layout mu mv t.rightPeriod nv b)
    · exact .inl (large_gap hL hn hp t.rightPeriod nv b mv)
  · have bu : Bounded L (2*B) U ρ := by
      intro d lo hi
      have e : cross (30*L) (chi L 1) bar.map U U 0 d =
          cross (30*L) (chi L 1) bar.map V V 0 d :=
        t.matchDiag 0 d (by omega) (by omega) (by omega) (by omega)
      rw [e]
      exact b d lo hi
    exact .inl (large_gap hL hn hp t.leftPeriod t.norm bu mu)

/-- Equation (10), with the maximizing positive frequency exhibited.
At L = 3B+2 the stronger empty-arc term alone applies. -/
theorem quantitative_overlap (hL : 0 < L) (hB : 1 ≤ B) (ha : 7 ≤ A) (_hb : A ≤ 9)
    (short : L < 4*B+2) (code : Code A B L hL U V) :
    0 < lower L B ∧ ∃ d : ℤ, 1 ≤ d ∧ d ≤ 2*B ∧
      let ρ := ‖cross (30*L) (chi L 1) bar.map V V 0 d‖
      Bounded L (2*B) V ρ ∧ lower L B ≤ ρ ∧ (L = 3*B+2 → gapTerm L B ≤ ρ) := by
  have t := (code_iff hL).mp code
  have hl := (Alternation.optional_lower hL U V t).2.1 ha
  have pos := lower_pos hB (by omega : 5 ≤ L) short
  let f (d : ℤ) := ‖cross (30*L) (chi L 1) bar.map V V 0 d‖
  let s := Finset.Icc (1:ℤ) (2*B)
  obtain ⟨d,hd,top⟩ := s.exists_max_image f ⟨1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have b : Bounded L (2*B) V (f d) := fun j lo hi => top j (Finset.mem_Icc.mpr ⟨lo, by omega⟩)
  refine ⟨pos,d,(Finset.mem_Icc.mp hd).1,(Finset.mem_Icc.mp hd).2,b,?_⟩
  rcases alternatives hL hB ha short t b with gap|⟨small,div⟩
  · exact ⟨min_le_of_right_le gap, fun _ => gap⟩
  · exact ⟨min_le_of_left_le small, fun eq => by omega⟩

end QS.Quantitative
