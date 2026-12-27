import Upgrade.Primes
import Upgrade.Rational

/-! Upper bounds for the larger-prime columns. Use the character
difference e(kx) − e(−kx), a constant multiple of a sine. Instead of
enumerating CRT tuples, translate by one local coordinate at a time. -/
noncomputable section
namespace QS.Primes
open SupportFourier Alternation
open scoped ComplexConjugate

variable {N q S : ℕ} {a k p b : ℤ} {U V : ℤ → ℂ}

lemma period_dvd {f : ℤ → ℂ} {n a : ℤ} (h : Function.Periodic f a) (d : a ∣ n) :
    Function.Periodic f n := by
  obtain ⟨k,rfl⟩ := d
  rw [mul_comm]
  simpa using h.int_mul k

lemma c_iff {p : ℕ} (h : p.Prime) (x : ℤ) :
    Nat.Coprime x.natAbs p ↔ ¬ (p:ℤ) ∣ x := by
  rw [Nat.coprime_comm, h.coprime_iff_not_dvd, ← Int.natAbs_dvd_natAbs]
  simp

lemma cp_add (x a : ℤ) (d : (S : ℤ) ∣ a) :
    Nat.Coprime (x+a).natAbs S ↔ Nat.Coprime x.natAbs S := by
  have e (y : ℤ) : Nat.Coprime y.natAbs S ↔ IsCoprime y (S : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def]
    simp [Nat.Coprime]
  obtain ⟨k,rfl⟩ := d
  rw [e,e]
  refine ⟨fun h => ?_,fun h => h.add_mul_left_left k⟩
  simpa [mul_neg] using h.add_mul_left_left (-k)

def flag (q S : ℕ) (x : ℤ) : ℂ :=
  if (q:ℤ) ∣ x ∧ Nat.Coprime x.natAbs S then 1 else 0

def uniform (x : ℤ) : ℂ := if x % 6 = 3 then 1 else 0

lemma flag_live (x : ℤ) : flag q S x ≠ 0 ↔ Q q S x := by simp [flag,Q]
lemma uniform_live (x : ℤ) : uniform x ≠ 0 ↔ P x := by simp [uniform,P]
lemma uniform_per : Function.Periodic uniform 6 := by
  intro x
  simp [uniform,show (x+6)%6 = x%6 by omega]

lemma flag_per (hq : (q:ℤ) ∣ a) (hs : (S:ℤ) ∣ a) :
    Function.Periodic (flag q S) a := by
  intro x
  simp only [flag,Int.dvd_add_left hq,cp_add _ _ hs]

lemma char_iff (hn : 0 < N) (i j : ℤ) :
    General.char N i = General.char N j ↔ (N : ℤ) ∣ i-j := by
  unfold General.char
  rw [chi_primitive hn, ← Int.dvd_iff_emod_eq_zero, ← mul_sub,
    Int.mul_dvd_mul_iff_left (by decide)]

lemma char_one (hn : 0 < N) (i : ℤ) : General.char N i = 1 ↔ (N : ℤ) ∣ i := by
  have z : General.char N 0 = 1 := by rw [← General.char_eq hn, zpow_zero]
  rw [← z, char_iff hn, sub_zero]

def series (N : ℕ) (f : ℤ → ℂ) (d : ℤ) :=
  ∑ x ∈ Finset.range N, f x * General.char N (d*x)

lemma cross_series (hn : 0 < N) (f g : ℤ → ℂ) (h d : ℤ) :
    General.C N f g h d = series N (fun x => f x * conj (g (x+h))) d := by
  unfold General.C cross series
  rw [Weyl.total_sum]
  simp only [General.char_eq hn]

lemma cancel (hn : 0 < N) (size : (N:ℤ) = p*a) (f : ℤ → ℂ)
    (per : Function.Periodic f a) (d : ℤ) (nd : ¬ p ∣ d) :
    series N f d = 0 := by
  let g (x : ℤ) := f x * General.char N (d*x)
  have periodic (x : ℤ) : g (x+N) = g x := by
    unfold g
    have e : General.char N (d*(x+N)) = General.char N (d*x) :=
      (char_iff hn _ _).mpr ⟨d,by ring⟩
    rw [e, period_dvd per (show a ∣ (N:ℤ) by rw [size]; exact dvd_mul_left _ _) x]
  have step (x : ℤ) : g (x+a) = g x * General.char N (d*a) := by
    unfold g
    rw [per x, mul_add, General.char_add hn,mul_assoc]
  have ex := Weyl.sum_translate N g periodic a
  simp only [step, ← Finset.sum_mul] at ex
  by_contra nz
  have eq := mul_left_cancel₀ (show ∑ i ∈ Finset.range N, g i ≠ 0 from nz)
    (ex.trans (mul_one _).symm)
  rw [char_one hn,size,Int.mul_dvd_mul_iff_right (by intro h; rw [h,mul_zero] at size; omega)] at eq
  exact nd eq

def wave (N : ℕ) (k x : ℤ) :=
  General.char N (k*x) - General.char N (-(k*x))

lemma wave_per (hn : 0 < N) (ha : (N:ℤ) ∣ k*a) : Function.Periodic (wave N k) a := by
  intro x
  unfold wave
  rw [(char_iff hn (k*(x+a)) (k*x)).mpr (by rw [mul_add,add_sub_cancel_left]; exact ha),
    (char_iff hn (-(k*(x+a))) (-(k*x))).mpr (by rw [mul_add,neg_add,add_sub_cancel_left]; exact dvd_neg.mpr ha)]

lemma wave_live (hn : 0 < N) (size : (N:ℤ) = p*a)
    (ha : a ∣ k) (hk : IsCoprime p (2*k)) (x : ℤ) :
    wave N k x ≠ 0 ↔ ¬ p ∣ x := by
  unfold wave
  rw [Ne,sub_eq_zero,char_iff hn,sub_neg_eq_add,← two_mul,← mul_assoc,size]
  apply not_congr
  constructor
  · intro h
    exact hk.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_right _ _) h)
  · intro h
    rw [mul_comm p a]
    exact mul_dvd_mul (dvd_mul_of_dvd_right ha _) h

lemma wave_conj (hn : 0 < N) (k x : ℤ) :
    conj (wave N k x) = - wave N k x := by
  simp [wave, General.char_conj hn, neg_sub]

lemma mixed_wave (hn : 0 < N) (size : (N:ℤ) = p*a)
    (f : ℤ → ℂ) (per : Function.Periodic f a)
    (k h d : ℤ) (plus : ¬p ∣ d+k) (minus : ¬p ∣ d-k) :
    series N (fun x => f x * wave N k (x+h)) d = 0 := by
  have e : series N (fun x => f x * wave N k (x+h)) d =
      series N f (d+k) * General.char N (k*h) -
      series N f (d-k) * General.char N (-(k*h)) := by
    unfold series
    rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only
    unfold wave
    rw [mul_add, neg_add, add_mul, sub_mul d]
    simp only [General.char_add hn,sub_eq_add_neg]
    ring
  rw [e,cancel hn size _ per _ plus,cancel hn size _ per _ minus,zero_mul,zero_mul,sub_zero]

lemma self_wave (hn : 0 < N) (size : (N:ℤ) = p*a)
    (g : ℤ → ℂ) (per : Function.Periodic g a)
    (k d : ℤ) (nz : ¬p ∣ d) (plus : ¬p ∣ d+2*k) (minus : ¬p ∣ d-2*k) :
    General.C N (fun x => g x * wave N k x) (fun x => g x * wave N k x) 0 d = 0 := by
  let f (x : ℤ) := g x * conj (g x)
  have fp : Function.Periodic f a := by intro x; unfold f; rw [per x]
  have e : General.C N (fun x => g x * wave N k x) (fun x => g x * wave N k x) 0 d =
      2*series N f d - series N f (d+2*k) - series N f (d-2*k) := by
    rw [cross_series hn]
    unfold series
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have inv : General.char N (k*x) * General.char N (-(k*x)) = 1 := by
      rw [← General.char_add hn, add_neg_cancel, ← General.char_eq hn, zpow_zero]
    dsimp only
    rw [add_zero,map_mul,wave_conj hn,add_mul,sub_mul d]
    unfold f wave
    rw [show (2:ℤ)*k*(x:ℤ) = k*x+k*x by ring]
    simp only [General.char_add hn,sub_eq_add_neg,neg_add]
    linear_combination 2*g x*conj (g x)*General.char N (d*x)*inv
  rw [e,cancel hn size _ fp _ nz,cancel hn size _ fp _ plus,cancel hn size _ fp _ minus]
  ring

lemma normalize (hn : 0 < N) (pu : Function.Periodic U (N:ℤ))
    (x : ℕ) (hx : x < N) (hu : U x ≠ 0) :
    ∃ s : ℂ, s ≠ 0 ∧ General.C N (Full.scaled s U) (Full.scaled s U) 0 0 = 1 := by
  let i : Weyl.Label 0 0 := ⟨0,0,by decide,by decide⟩
  let u := General.error N U i
  have p : General.Period N U := fun y k => period_dvd pu (dvd_mul_left _ k) y
  have nz : u ≠ 0 := by
    intro eq
    have e := congrArg (fun v : General.Register N => v ⟨x,hx⟩) eq
    change U (x-0) * General.char N (0*(x-0)) = 0 at e
    rw [sub_zero, zero_mul, ← General.char_eq hn, zpow_zero, mul_one] at e
    exact hu e
  have ne : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr nz)
  have e := General.error_inner hn U U p p i i
  rw [inner_self_eq_norm_sq_to_K, sub_self, mul_zero, neg_zero,
    ← General.char_eq hn, zpow_zero, one_mul] at e
  let s := (‖u‖ : ℂ)⁻¹
  refine ⟨s, inv_ne_zero ne, ?_⟩
  have scaled : General.C N (Full.scaled s U) (Full.scaled s U) 0 0 =
      General.C N U U 0 0 * (s * conj s) := by
    unfold General.C cross Full.scaled
    rw [← total_scale]
    apply total_congr
    intro j _
    rw [map_mul]
    ring
  rw [scaled, ← e, show conj s = s by unfold s; rw [map_inv₀,Complex.conj_ofReal]]
  change (‖u‖ : ℂ)^2 * ((‖u‖ : ℂ)⁻¹ * (‖u‖ : ℂ)⁻¹) = 1
  field_simp

lemma scale_C (u v : ℂ) (U V : ℤ → ℂ) (h d : ℤ) :
    General.C N (Full.scaled u U) (Full.scaled v V) h d =
      General.C N U V h d * (u * conj v) := by
  unfold General.C cross Full.scaled
  rw [← total_scale]
  apply total_congr
  intro i _
  rw [map_mul]
  ring

lemma assemble (hn : 0 < N) (div : 6 ∣ (N:ℤ)) (hq : 7 ≤ q)
    (hc : q.Coprime S) (large : q < N)
    (pV : Function.Periodic V (N:ℤ))
    (live : ∀ x, V x ≠ 0 ↔ Q q S x)
    (mixed : ∀ h d : ℤ, -2 ≤ d → d ≤ 2 → General.C N uniform V h d = 0)
    (self : ∀ d : ℤ, -2 ≤ d → d ≤ 2 → d ≠ 0 → General.C N V V 0 d = 0)
    (size : 12 < N) :
    ∃ u v : ℂ, u ≠ 0 ∧ v ≠ 0 ∧
      Valid P (Q q S) 1 1 N (Full.scaled u uniform) (Full.scaled v V) := by
  have pU := period_dvd uniform_per div
  obtain ⟨u,nu,hu⟩ := normalize hn pU 3 (by omega) ((uniform_live _).mpr (by unfold P; decide))
  obtain ⟨v,nv,hv⟩ := normalize hn pV q large
    ((live _).mpr ⟨dvd_refl _,by simpa using hc⟩)
  have uoff (h d : ℤ) (hl : -2 ≤ h) (hh : h ≤ 2) (dl : -2 ≤ d) (dh : d ≤ 2)
      (off : h ≠ 0 ∨ d ≠ 0) : General.C N uniform uniform h d = 0 := by
    by_cases hz : h = 0
    · subst h
      rw [cross_series hn]
      obtain ⟨n,en⟩ := div
      exact cancel hn (en.trans (mul_comm _ _))
        _ (fun x => by rw [add_zero,add_zero,uniform_per x]) d (by
          intro h
          apply (off.resolve_left (by simp))
          exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega))
    · apply total_zero
      intro i _
      unfold uniform
      split <;> split <;> simp
      omega
  have voff (h d : ℤ) (hl : -2 ≤ h) (hh : h ≤ 2) (dl : -2 ≤ d) (dh : d ≤ 2)
      (off : h ≠ 0 ∨ d ≠ 0) : General.C N V V h d = 0 := by
    by_cases hz : h = 0
    · subst h
      exact self d dl dh (off.resolve_left (by simp))
    apply total_zero
    intro i _
    by_cases a : V i = 0
    · rw [a,zero_mul,zero_mul]
    have b : V (i+h) = 0 := by
      by_contra b
      have e : (q:ℤ) ∣ h := (Int.dvd_add_right ((live _).mp a).1).mp ((live _).mp b).1
      exact hz (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs e (by omega))
    rw [b, map_zero,mul_zero,zero_mul]
  refine ⟨u,v,nu,nv,fun x k => by unfold Full.scaled; rw [period_dvd pU (dvd_mul_left _ k) x],
    fun x k => by unfold Full.scaled; rw [period_dvd pV (dvd_mul_left _ k) x],
    fun x h => (uniform_live x).mp (left_ne_zero_of_mul h),
    fun x h => (live x).mp (left_ne_zero_of_mul h),hu,?_,?_⟩
  · intro h d _ _ l r
    change General.C N _ _ _ _ = _
    rw [scale_C,mixed _ _ (by omega) (by omega),zero_mul]
  · intro h d l r lo hi
    change General.C N _ _ _ _ = General.C N _ _ _ _
    by_cases off : h ≠ 0 ∨ d ≠ 0
    · rw [scale_C,scale_C,uoff _ _ (by omega) (by omega) (by omega) (by omega) off,
        voff _ _ (by omega) (by omega) (by omega) (by omega) off,zero_mul,zero_mul]
    simp only [not_or, not_not] at off
    rw [off.1,off.2]
    exact hu.trans hv.symm

lemma choose_mode (p a b : ℤ) (co : IsCoprime a p) :
    ∃ k, a ∣ k ∧ p ∣ k - b := by
  obtain ⟨u,v,e⟩ := co
  exact ⟨u*a*b, dvd_mul_of_dvd_left (dvd_mul_left _ _) _, -v*b, by
    linear_combination b*e⟩

lemma mode_unit {p : ℕ} (h : p.Prime) (k : ℤ) (hk : ¬ (p:ℤ) ∣ 2*k) :
    IsCoprime (p:ℤ) (2*k) := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm]
  exact (c_iff h _).mpr hk

/-- At every prime from eleven the 5- and 7-coordinate differences
give an unrestricted-amplitude construction in just one period. -/
theorem one_upper {q S : ℕ} (_hp : q.Prime) (hq : 11 ≤ q)
    (hs : Squarefree S) (hd : 210 ∣ S) (hc : q.Coprime S) :
    ∃ U V, Valid P (Q q S) 1 1 (q*S*1) U V ∧
      (∀ x, P x → U x ≠ 0) ∧ (∀ x, Q q S x → V x ≠ 0) := by
  rw [mul_one]
  obtain ⟨T,rfl⟩ := hd
  let N := q*(210*T)
  let a : ℤ := q*(42*(T:ℤ))
  let b : ℤ := q*(30*(T:ℤ))
  have an : (N:ℤ) = 5*a := by unfold N a; push_cast; ring
  have bn : (N:ℤ) = 7*b := by unfold N b; push_cast; ring
  have co5 : IsCoprime a 5 := by
    have e : (q*(42*T)).Coprime 5 := by
      exact Nat.Coprime.mul_left (Nat.Coprime.of_dvd_right (by omega : 5 ∣ 210*T) hc)
        (Nat.coprime_of_squarefree_mul (by rwa [show 42*T*5 = 210*T by omega]))
    unfold a
    exact_mod_cast e.isCoprime
  have co7 : IsCoprime b 7 := by
    have e : (q*(30*T)).Coprime 7 := by
      exact Nat.Coprime.mul_left (Nat.Coprime.of_dvd_right (by omega : 7 ∣ 210*T) hc)
        (Nat.coprime_of_squarefree_mul (by rwa [show 30*T*7 = 210*T by omega]))
    unfold b
    exact_mod_cast e.isCoprime
  obtain ⟨k,ak,hk⟩ := choose_mode 5 a 1 co5
  obtain ⟨l,bl,hl⟩ := choose_mode 7 b 3 co7
  have ku : IsCoprime 5 (2*k) := mode_unit (p:=5) (by decide) k (by omega)
  have lu : IsCoprime 7 (2*l) := mode_unit (p:=7) (by decide) l (by omega)
  have nt : 0 < T := by have := hs.ne_zero; omega
  have lt : 210*q ≤ N := by
    unfold N
    rw [mul_comm]
    exact Nat.mul_le_mul_left q (by omega)
  have hn : 0 < N := by omega
  have pk : Function.Periodic (wave N k) b := by
    apply wave_per hn
    rw [bn]
    have d : (7:ℤ) ∣ a := ⟨q*6*T, by unfold a; ring⟩
    exact mul_dvd_mul (dvd_trans d ak) (dvd_refl _)
  have pl : Function.Periodic (wave N l) a := by
    apply wave_per hn
    rw [an]
    have d : (5:ℤ) ∣ b := ⟨q*6*T, by unfold b; ring⟩
    exact mul_dvd_mul (dvd_trans d bl) (dvd_refl _)
  let F := flag q (6*T)
  let W := F * wave N k
  let V := W * wave N l
  have fa : Function.Periodic F a := flag_per (dvd_mul_right _ _) ⟨7*q,by unfold a; push_cast; ring⟩
  have fb : Function.Periodic F b := flag_per (dvd_mul_right _ _) ⟨5*q,by unfold b; push_cast; ring⟩
  have wb : Function.Periodic W b := fb.mul pk
  have per : Function.Periodic V (N:ℤ) :=
    (period_dvd wb (bn.symm ▸ dvd_mul_left b 7)).mul
      (period_dvd pl (an.symm ▸ dvd_mul_left a 5))
  have live (x : ℤ) : V x ≠ 0 ↔ Q q (210*T) x := by
    change F x * wave N k x * wave N l x ≠ 0 ↔ _
    rw [mul_ne_zero_iff, mul_ne_zero_iff, wave_live hn an ak ku, wave_live hn bn bl lu]
    unfold F
    rw [flag_live, Q, Q, show 210*T = 6*T*5*7 by omega,
      Nat.coprime_mul_iff_right (n:=7), Nat.coprime_mul_iff_right (n:=5),
      c_iff (by decide : Nat.Prime 5), c_iff (by decide : Nat.Prime 7)]
    simp only [Nat.cast_ofNat, and_assoc]
  have divb : (6:ℤ) ∣ b := by unfold b; exact ⟨q*5*T, by ring⟩
  have div : (6:ℤ) ∣ N := dvd_trans divb (bn.symm ▸ dvd_mul_left b 7)
  have mixed (h d : ℤ) (lo : -2 ≤ d) (hi : d ≤ 2) : General.C N uniform V h d = 0 := by
    rw [cross_series hn]
    let f (x : ℤ) := -(uniform x * conj (W (x+h)))
    have pf : Function.Periodic f b := by
      intro x
      unfold f
      rw [period_dvd uniform_per divb x, add_right_comm x b h, wb (x+h)]
    have eq : (fun x => uniform x * conj (V (x+h))) = fun x => f x * wave N l (x+h) := by
      funext x
      change uniform x * conj (W (x+h)*wave N l (x+h)) = _
      rw [map_mul,wave_conj hn]
      unfold f
      ring
    rw [eq]
    exact mixed_wave hn bn f pf l h d (by omega) (by omega)
  have self (d : ℤ) (lo : -2 ≤ d) (hi : d ≤ 2) (nd : d ≠ 0) : General.C N V V 0 d = 0 := by
    by_cases small : -1 ≤ d ∧ d ≤ 1
    · have eq : V = fun x => (F*wave N l) x * wave N k x := by
        funext x
        simp only [V,W,Pi.mul_apply]
        ring
      rw [eq]
      exact self_wave hn an _ (fa.mul pl) k d (by omega) (by omega) (by omega)
    exact self_wave hn bn W wb l d (by omega) (by omega) (by omega)
  obtain ⟨u,v,nu,nv,t⟩ := assemble hn div (by omega : 7 ≤ q) hc (by omega) per live
    mixed self (by omega)
  exact ⟨_,_,t,fun x hx => mul_ne_zero ((uniform_live _).mpr hx) nu,
    fun x hx => mul_ne_zero ((live _).mpr hx) nv⟩

end QS.Primes
