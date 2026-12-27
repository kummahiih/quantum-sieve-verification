import Upgrade.Equality

/-! Block frequencies in the equality case of Theorem 2. -/

noncomputable section
namespace QS.Bands
open scoped InnerProductSpace ComplexConjugate
open SupportPrice SupportFourier

variable {L w A B : ℕ} {U V : ℤ → ℂ}

/-- Block character of signed frequency k at block 1. -/
def tone (L : ℕ) (k : ℤ) := chi L (30*k)

theorem tone_add (hL : 0 < L) (i j : ℤ) : tone L (i+j) = tone L i * tone L j := by
  unfold tone
  rw [mul_add]
  exact (circle L hL).add _ _

theorem tone_mod (hL : 0 < L) (i : ℤ) : tone L (i%L) = tone L i := by
  apply (chi_primitive hL _ _).mpr
  apply Int.emod_eq_zero_of_dvd
  refine ⟨-(i / L), ?_⟩
  have e := Int.emod_add_mul_ediv i L
  rw [show (i % L : ℤ) = i - L * (i / L) by omega]
  ring

theorem root_tone (hL : 0 < L) (a : ℂ) (nz : a ≠ 0) (root : a^L = 1) :
    ∃ k : ℤ, 0 ≤ k ∧ k < L ∧ a = tone L k := by
  have e : Complex.exp (↑L * Complex.log a) = 1 := by
    rw [Complex.exp_nat_mul, Complex.exp_log nz, root]
  obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp e
  refine ⟨k%L,Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega),?_⟩
  rw [tone_mod hL]
  have lt : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have eq : Complex.log a =
      (↑(2*Real.pi*(↑(30*k : ℤ) : ℝ)/(30*L) : ℝ) : ℂ) * Complex.I := by
    apply mul_left_cancel₀ lt
    rw [hk]
    push_cast
    field_simp
  rw [← Complex.exp_log nz, eq]
  rfl

theorem row_power {a : ℂ} {r : ℤ}
    (step : ∀ x : ℤ, x%30 = r%30 → U (x+30) = a * U x)
    (n : ℕ) : row U r n = a^n * U r := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    unfold row at ih ⊢
    rw [show 30*((n.succ : ℕ) : ℤ)+r = 30*n+r+30 by omega, step _ (by omega), ih, pow_succ]
    ring

theorem row_root {a : ℂ} {r : ℤ} (per : Periodic L U) (nz : U r ≠ 0)
    (step : ∀ x : ℤ, x%30 = r%30 → U (x+30) = a * U x) : a^L = 1 := by
  have e := row_power step L
  unfold row at e
  rw [show 30*(L : ℤ)+r = r+1*(↑(30*L : ℕ) : ℤ) by omega, per] at e
  exact mul_right_cancel₀ nz (e.symm.trans (one_mul _).symm)

/-- Disjoint bands prohibit the second block ratio from lying in
the first interval. This also applies after reversing the two rows. -/
theorem avoids {r s : ℤ} {a b : ℂ} (hL : 0 < L) (hw : 0 < w)
    (u : U r ≠ 0) (v : V s ≠ 0)
    (step : ∀ x : ℤ, x%30 = r%30 → U (x+30) = a * U x)
    (step' : ∀ x : ℤ, x%30 = s%30 → V (x+30) = b * V x)
    (orth : ∀ i j, ⟪band L w (row V s) i,band L w (row U r) j⟫_ℂ = 0)
    (k : ℤ) (lo : 0 ≤ k) (hi : k < w) : b ≠ a * tone L k := by
  intro eq
  let i : Fin w := ⟨0,hw⟩
  let j : Fin w := ⟨k.toNat,by omega⟩
  let f := band L w (row U r) j
  let g := band L w (row V s) i
  have hz : chi L 0 = 1 := (circle L hL).zero
  have rel : V s • f = U r • g := by
    apply PiLp.ext
    intro t
    have e : tone L k ^ t.val = chi L (30*(j.val : ℤ)*t.val) := by
      rw [show (j.val : ℤ) = k by dsimp [j]; omega]
      exact frequency (circle L hL) _ _
    change V s * (row U r t * chi L (30*(j.val : ℤ)*t.val)) =
      U r * (row V s t * chi L (30*(0 : ℤ)*t.val))
    rw [row_power step, row_power step', eq, mul_pow, e, mul_zero, zero_mul, hz]
    ring
  have e : ⟪V s • f,V s • f⟫_ℂ = 0 := by
    conv_lhs => lhs; rw [rel]
    rw [inner_smul_left, inner_smul_right, show ⟪g,f⟫_ℂ = 0 from orth i j, mul_zero, mul_zero]
  have fz := (smul_eq_zero.mp (inner_self_eq_zero.mp e)).resolve_left v
  have at0 := congrArg (fun p : Blocks L => p ⟨0,hL⟩) fz
  change row U r 0 * chi L _ = 0 at at0
  exact u (by simpa [row] using (mul_eq_zero.mp at0).resolve_right (chi_nonzero _ _))

def Spaced (L w : ℕ) (a b : ℂ) : Prop :=
  ∀ k : ℤ, 0 ≤ k → k < w → b ≠ a * tone L k

theorem spacing {r s : ℤ} {a b : ℂ} (hL : 0 < L) (hw : 0 < w)
    (u : U r ≠ 0) (v : V s ≠ 0)
    (step : ∀ x : ℤ, x%30 = r%30 → U (x+30) = a * U x)
    (step' : ∀ x : ℤ, x%30 = s%30 → V (x+30) = b * V x)
    (orth : ∀ i j, ⟪band L w (row V s) i,band L w (row U r) j⟫_ℂ = 0) :
    Spaced L w a b ∧ Spaced L w b a :=
  ⟨avoids hL hw u v step step' orth,
   avoids hL hw v u step' step (fun i j => inner_eq_zero_symm.mp (orth j i))⟩

/-- After subtracting the first frequency, the other two must be
w and 2w, in either order. -/
theorem tile (hL : 0 < L) (sat : L = 3*w) (a b c : ℂ)
    (ab : Spaced L w a b ∧ Spaced L w b a) (ac : Spaced L w a c ∧ Spaced L w c a)
    (bc : Spaced L w b c ∧ Spaced L w c b)
    (ar : a ≠ 0 ∧ a^L = 1) (br : b ≠ 0 ∧ b^L = 1) (cr : c ≠ 0 ∧ c^L = 1) :
    ∃ k f g : ℤ, a = tone L k ∧ b = tone L (k+f) ∧ c = tone L (k+g) ∧
      ((f = w ∧ g = 2*w) ∨ (f = 2*w ∧ g = w)) := by
  obtain ⟨k,_,_,ha⟩ := root_tone hL a ar.1 ar.2
  obtain ⟨f,fl,fh,hf⟩ := root_tone hL (b/a) (div_ne_zero br.1 ar.1)
    (by rw [div_pow, br.2, ar.2, div_one])
  obtain ⟨g,gl,gh,hg⟩ := root_tone hL (c/a) (div_ne_zero cr.1 ar.1)
    (by rw [div_pow, cr.2, ar.2, div_one])
  have hb : b = a * tone L f := by rw [← hf, mul_div_cancel₀ _ ar.1]
  have hc : c = a * tone L g := by rw [← hg, mul_div_cancel₀ _ ar.1]
  have lim (d : ℤ) (lo : 0 ≤ d) (hi : d < L) {y : ℂ}
      (sep : Spaced L w a y ∧ Spaced L w y a) (e : y = a * tone L d) :
      w ≤ d ∧ d ≤ 2*w := by
    constructor
    · exact le_of_not_gt (fun h => sep.1 d lo h e)
    · by_contra! h
      apply sep.2 (L-d) (by omega) (by omega)
      rw [e, mul_assoc, ← tone_add hL, add_sub_cancel, ← tone_mod hL L, Int.emod_self]
      have hz : tone L 0 = 1 := by
        unfold tone
        rw [mul_zero]
        exact (circle L hL).zero
      rw [hz,mul_one]
  have p := lim f fl fh ab hb
  have q := lim g gl gh ac hc
  refine ⟨k,f,g,ha,by rw [tone_add hL, ← ha, hb],by rw [tone_add hL, ← ha, hc],?_⟩
  rcases le_total f g with h|h
  · have d : (w : ℤ) ≤ g-f := by
      apply le_of_not_gt
      intro lt
      apply bc.1 (g-f) (by omega) lt
      rw [hb,hc,mul_assoc,← tone_add hL,add_sub_cancel]
    omega
  · have d : (w : ℤ) ≤ f-g := by
      apply le_of_not_gt
      intro lt
      apply bc.2 (f-g) (by omega) lt
      rw [hb,hc,mul_assoc,← tone_add hL,add_sub_cancel]
    omega

/-- The three actual frequencies before applying the common modulation. -/
theorem frequencies (hL : 0 < L) (hA : 10 ≤ A) (sat : L = 3*(2*B+1))
    (t : Tests (circle L hL) A B U V)
    (u : ∀ x, x%6 = 3 → U x ≠ 0)
    (v : ∀ x, (x%30 = 5 ∨ x%30 = 25) → V x ≠ 0) :
    ∃ k f g : ℤ,
      ((f = 2*B+1 ∧ g = 2*(2*B+1)) ∨ (f = 2*(2*B+1) ∧ g = 2*B+1)) ∧
      (∀ x : ℤ, U (x+30) = tone L k * U x) ∧
      (∀ x : ℤ, x%30 = 5 → V (x+30) = tone L (k+f) * V x) ∧
      (∀ x : ℤ, x%30 = 25 → V (x+30) = tone L (k+g) * V x) := by
  obtain ⟨a,b,c,na,nb,nc,ha,hb,hc⟩ := saturation hL hA sat t u v
  have ha' (x : ℤ) (_ : x%30 = 9%30) := ha x
  have hw : 0 < 2*B+1 := by omega
  have u9 := u 9 (by decide)
  have v5 := v 5 (by decide)
  have v25 := v 25 (by decide)
  have ab := spacing hL hw u9 v5 ha' hb
    (isolated_pair (B:=B) hL U V t.leftPeriod t.rightPeriod 9 5
      (by intro x ux vy; have := t.leftMask _ ux; have := t.rightMask _ vy; omega)
      (fun d => t.mixed _ d (by omega) (by omega)))
  have ac := spacing hL hw u9 v25 ha' hc
    (isolated_pair (B:=B) hL U V t.leftPeriod t.rightPeriod 9 25
      (by intro x ux vy; have := t.leftMask _ ux; have := t.rightMask _ vy; omega)
      (fun d => t.mixed _ d (by omega) (by omega)))
  have bc := spacing hL hw v5 v25 hb hc
    (isolated_pair (B:=B) hL V V t.rightPeriod t.rightPeriod 5 25
      (by intro x vx vy; have := t.rightMask _ vx; have := t.rightMask _ vy; omega)
      (fun d dl dh => (SupportGram.off_shift _ _ _ U V bar.zero t.leftMask t.rightMask
        20 d (by decide) (by decide) (by decide)
        (t.matchDiag 20 d (by omega) (by omega) dl dh)).2))
  obtain ⟨k,f,g,ak,bf,cg,order⟩ := tile hL sat a b c ab ac bc
    ⟨na,row_root t.leftPeriod u9 ha'⟩ ⟨nb,row_root t.rightPeriod v5 hb⟩
    ⟨nc,row_root t.rightPeriod v25 hc⟩
  subst a b c
  exact ⟨k,f,g,by omega,ha,hb,hc⟩

/-- Application of the common modulation Z^(-k). -/
def remove (L : ℕ) (k : ℤ) (F : ℤ → ℂ) (x : ℤ) := F x * chi L (-k*x)

lemma remove_step (hL : 0 < L) (k f x : ℤ)
    (h : U (x+30) = tone L (k+f) * U x) :
    remove L k U (x+30) = tone L f * remove L k U x := by
  have add (i j : ℤ) : chi L (i+j) = chi L i * chi L j := (circle L hL).add _ _
  unfold remove
  rw [h]
  unfold tone
  rw [show -(k : ℤ)*(x+30) = -k*x+ -(30*k) by ring, add,
      show 30*(k+f) = 30*k+30*f by ring, add]
  have inv : chi L (30*k) * chi L (-(30*k)) = 1 := inverse (circle L hL) _
  calc
    _ = chi L (30*f) * (U x * chi L (-k*x)) * (chi L (30*k) * chi L (-(30*k))) := by ring
    _ = _ := by rw [inv, mul_one]

lemma step_all (hL : 0 < L) (r f : ℤ)
    (step : ∀ x : ℤ, x%30 = r%30 → U (x+30) = tone L f * U x) (t : ℤ) :
    U (30*t+r) = U r * chi L (30*f*t) := by
  have add (i j : ℤ) : chi L (i+j) = chi L i * chi L j := (circle L hL).add _ _
  have hz : chi L 0 = 1 := (circle L hL).zero
  induction t using Int.induction_on with
  | zero => simp [hz]
  | succ n ih =>
    rw [show 30*((n : ℤ)+1)+r = 30*n+r+30 by omega, step _ (by omega), ih,
      mul_add, mul_one, add]
    unfold tone
    ring
  | pred n ih =>
    apply mul_left_cancel₀ (chi_nonzero L (30*f))
    change tone L f * U _ = _
    rw [← step _ (by omega), show 30*(-(n : ℤ)-1)+r+30 = 30*(-(n : ℤ))+r by omega, ih]
    rw [show 30*f*(-(n : ℤ)) = 30*f + 30*f*(-(n : ℤ)-1) by ring, add]
    ring

/-- Common modulation multiplies each comparison by a single phase. -/
theorem remove_cross (hL : 0 < L) (k h d : ℤ) :
    Weyl.C (circle L hL) (remove L k U) (remove L k V) h d =
      Weyl.C (circle L hL) U V h d * chi L (k*h) := by
  have add (i j : ℤ) : chi L (i+j) = chi L i * chi L j := (circle L hL).add _ _
  unfold Weyl.C cross remove
  rw [← total_scale]
  apply total_congr
  intro i _
  rw [bar.mul, show bar.map (chi L (-k*(i+h))) = chi L (-(-k*(i+h))) from (circle L hL).conj _]
  have e : chi L (-k*i) * chi L (-(-k*(i+h))) = chi L (k*h) := by
    rw [← add, show -k*(i : ℤ) + -(-k*(i+h)) = k*h by ring]
  rw [← e]
  ring

/-- The five-entry row and its cyclic autocorrelations. -/
def corr (F : ℤ → ℂ) (j : ℤ) :=
  ∑ i ∈ Finset.range 5, F (6*(i : ℤ)+3) * conj (F (6*(i+j)+3))

theorem row_sum (hL : 0 < L) (P : ∀ x : ℤ, U (x+30) = U x)
    (mask : ∀ x, U x ≠ 0 → x%6 = 3) (j : ℤ) :
    Weyl.C (circle L hL) U U (6*j) 0 = (L : ℂ) * corr U j := by
  have turn (x n : ℤ) : U (30*n+x) = U x := by
    have hz : tone L 0 = 1 := by unfold tone; rw [mul_zero]; exact (circle L hL).zero
    have step (y : ℤ) (_ : y%30 = x%30) : U (y+30) = tone L 0 * U y := by rw [hz,one_mul,P]
    rw [step_all hL x 0 step, mul_zero, zero_mul,
      show chi L 0 = 1 from (circle L hL).zero,mul_one]
  let F (i : ℕ) := U (6*(i : ℤ)+3) * conj (U (6*(i+j)+3))
  have block (n : ℕ) : total (5*n) F = (n : ℂ)*corr U j := by
    induction n with
    | zero => simp [total]
    | succ k ih =>
      have e : total 5 (fun i => F (5*k+i)) = corr U j := by
        unfold corr
        rw [← Weyl.total_sum]
        apply total_congr
        intro i _
        unfold F
        rw [show 6*(↑(5*k+i : ℕ) : ℤ)+3 = 30*k+(6*i+3) by omega,
          show 6*(↑(5*k+i : ℕ)+j)+3 = 30*k+(6*(i+j)+3) by omega,
          turn,turn]
      rw [Nat.mul_succ, total_add, ih, e, Nat.cast_succ, add_mul, one_mul]
  unfold Weyl.C cross
  simp only [zero_mul, zpow_zero, mul_one]
  rw [show 30*L = 6*(5*L) by omega]
  rw [one_residue 6 (5*L) 3 _ (by decide) (by
    intro x _ ne
    have z : U x = 0 := by
      by_contra h
      have := mask _ h
      omega
    rw [z,zero_mul]), ← block L]
  apply total_congr
  intro i _
  unfold F
  rw [show (↑(6*i+3 : ℕ) : ℤ) = 6*(i : ℤ)+3 by omega,
      show 6*(i : ℤ)+3+6*j = 6*(i+j)+3 by omega]
  rfl

theorem row_correlation (hL : 0 < L) (hA : 10 ≤ A) (t : Tests (circle L hL) A B U V)
    (k : ℤ) (p : ∀ x : ℤ, remove L k U (x+30) = remove L k U x)
    (j : ℤ) (nj : j%5 ≠ 0) : corr (remove L k U) j = 0 := by
  let m := (j+2)%5-2
  have small : -2 ≤ m ∧ m ≤ 2 ∧ m ≠ 0 := by unfold m; omega
  have z := (SupportGram.off_shift _ _ _ U V bar.zero t.leftMask t.rightMask
      (6*m) 0 (by omega) (by omega) (by omega)
      (t.matchDiag (6*m) 0 (by omega) (by omega) (by omega) (by omega))).1
  have mask (x : ℤ) (hx : remove L k U x ≠ 0) : x%6 = 3 :=
    t.leftMask _ (left_ne_zero_of_mul hx)
  have cm : corr (remove L k U) m = 0 := by
    refine (mul_eq_zero.mp (show (L : ℂ)*corr (remove L k U) m = 0 from ?_)).resolve_left
      (by exact_mod_cast hL.ne')
    rw [← row_sum hL p mask, remove_cross, show Weyl.C (circle L hL) U U (6*m) 0 = 0 from z,
      zero_mul]
  rw [← cm]
  apply Finset.sum_congr rfl
  intro i _
  have hn : tone L 0 = 1 := by unfold tone; rw [mul_zero]; exact (circle L hL).zero
  let x := 6*((i : ℤ)+m)+3
  have step (y : ℤ) (_ : y%30 = x%30) :
      remove L k U (y+30) = tone L 0 * remove L k U y := by rw [hn,one_mul,p]
  rw [show 6*((i : ℤ)+j)+3 = 30*((j+2)/5)+x by unfold x m; omega,
      step_all hL x 0 step, mul_zero, zero_mul,
      show chi L 0 = 1 from (circle L hL).zero,mul_one]

/-- Characterization of the rows after a common modulation. Keeping the
full integer lifts makes the five-site cyclic correlations literal. -/
def NormalForm (L B : ℕ) (X Y : ℤ → ℂ) (f g : ℤ) : Prop :=
  ((f = 2*B+1 ∧ g = 2*(2*B+1)) ∨ (f = 2*(2*B+1) ∧ g = 2*B+1)) ∧
  (∀ x : ℤ, X (x+30) = X x) ∧
  (∀ j : ℤ, j%5 ≠ 0 → corr X j = 0) ∧
  (∀ t : ℤ, Y (30*t+5) = Y 5 * chi L (30*f*t)) ∧
  (∀ t : ℤ, Y (30*t+25) = Y 25 * chi L (30*g*t))

theorem normal_form (hL : 0 < L) (hA : 10 ≤ A) (sat : L = 3*(2*B+1))
    (t : Tests (circle L hL) A B U V)
    (u : ∀ x, x%6 = 3 → U x ≠ 0)
    (v : ∀ x, (x%30 = 5 ∨ x%30 = 25) → V x ≠ 0) :
    ∃ k f g : ℤ, NormalForm L B (remove L k U) (remove L k V) f g ∧
      (∀ j : ℤ, remove L k U (6*j+3) ≠ 0) ∧ remove L k V 5 ≠ 0 ∧ remove L k V 25 ≠ 0 := by
  obtain ⟨k,f,g,order,ha,hb,hc⟩ := frequencies hL hA sat t u v
  have p (x : ℤ) : remove L k U (x+30) = remove L k U x := by
    have eq := remove_step (U:=U) hL k 0 x (by rw [add_zero, ha])
    have hn : tone L 0 = 1 := by unfold tone; rw [mul_zero]; exact (circle L hL).zero
    rwa [hn,one_mul] at eq
  refine ⟨k,f,g,⟨order,p,row_correlation hL hA t k p,?_,?_⟩,?_,?_,?_⟩
  · exact step_all hL 5 f (fun x hx => remove_step hL k f x (hb x hx))
  · exact step_all hL 25 g (fun x hx => remove_step hL k g x (hc x hx))
  · exact fun j => mul_ne_zero (u _ (by omega)) (chi_nonzero _ _)
  · exact mul_ne_zero (v _ (by decide)) (chi_nonzero _ _)
  · exact mul_ne_zero (v _ (by decide)) (chi_nonzero _ _)

end QS.Bands
end
