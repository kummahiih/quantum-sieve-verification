import Upgrade.PrimeUpper

/-! Three physical periods suffice simultaneously for the flat and
rational-ratio restrictions. A periodic primitive of the balanced
signs makes the zero-frequency sum telescope. -/
noncomputable section
namespace QS.Primes
open SupportFourier Alternation
open scoped ComplexConjugate

def sign5 (x : ℤ) : ℤ :=
  if x%5 = 0 then 0 else if x%5 ≤ 2 then 1 else -1

def primitive5 (x : ℤ) : ℤ :=
  if x%5 ≤ 1 then 0 else if x%5 = 3 then 2 else 1

lemma telescope (x k : ℤ) (hk : 5 ∣ k - 1) :
    sign5 x = primitive5 (x+k) - primitive5 x := by
  unfold sign5 primitive5
  split_ifs <;> omega

def signed (q T : ℕ) (x : ℤ) : ℂ := flag q (6*T) x * sign5 x

lemma signed_live (q T : ℕ) (x : ℤ) : signed q T x ≠ 0 ↔ Q q (30*T) x := by
  rw [signed,mul_ne_zero_iff,flag_live,Int.cast_ne_zero,Q,Q,
    show 30*T = 6*T*5 by omega,Nat.coprime_mul_iff_right (n:=5),
    c_iff (by decide : Nat.Prime 5)]
  simp only [Nat.cast_ofNat,Int.dvd_iff_emod_eq_zero,and_assoc]
  unfold sign5
  split_ifs <;> simp [*]

lemma signed_values (q T : ℕ) (x : ℤ) :
    signed q T x = 0 ∨ signed q T x = 1 ∨ signed q T x = -1 := by
  unfold signed flag sign5
  split_ifs <;> simp

lemma signed_per (q T : ℕ) : Function.Periodic (signed q T) (q*(30*(T:ℤ))) := by
  intro x
  have pf : Function.Periodic (flag q (6*T)) (q*(30*(T:ℤ))) :=
    flag_per (dvd_mul_right _ _) ⟨q*5,by push_cast; ring⟩
  have step : (x+q*(30*(T:ℤ)))%5 = x%5 := by
    rw [show (q:ℤ)*(30*T) = q*(6*T)*5 by ring,Int.add_mul_emod_self_right]
  unfold signed sign5
  rw [pf x,step]

lemma signs_flat {U : ℤ → ℂ} (vals : ∀ x, U x = 0 ∨ U x = 1 ∨ U x = -1) :
    Full.Flat U := by
  intro x y hx hy
  rcases (vals x).resolve_left hx with e | e <;>
    rcases (vals y).resolve_left hy with f | f <;> simp [e,f]

lemma signs_int {U : ℤ → ℂ} (vals : ∀ x, U x = 0 ∨ U x = 1 ∨ U x = -1) (x : ℤ) :
    ∃ n : ℤ, U x = n := by
  rcases vals x with e | e | e
  · exact ⟨0, by simp [e]⟩
  · exact ⟨1, by simp [e]⟩
  · exact ⟨-1, by simp [e]⟩

lemma signed_zero {q T N : ℕ} (size : (N:ℤ) = 15*(q*(6*(T:ℤ))))
    (cop : IsCoprime ((q:ℤ)*(6*T)) 5) (h : ℤ) :
    General.C N uniform (signed q T) h 0 = 0 := by
  let a := (q:ℤ)*(6*T)
  obtain ⟨k,ak,hk⟩ := choose_mode 5 a 1 cop
  let g (x : ℤ) := uniform x * conj (flag q (6*T) (x+h))
  let f (x : ℤ) := g x * ↑(primitive5 (x+h))
  have p : Function.Periodic g a := by
    have d : 6 ∣ a := ⟨q*T, by unfold a; ring⟩
    have pf : Function.Periodic (flag q (6*T)) a :=
      flag_per (dvd_mul_right _ _) ⟨q,by unfold a; push_cast; ring⟩
    intro x
    unfold g
    rw [period_dvd uniform_per d x,add_right_comm x a h,pf (x+h)]
  have per (x : ℤ) : f (x+N) = f x := by
    have e : (x+(N:ℤ)+h)%5 = (x+h)%5 := by
      rw [add_right_comm x _ h, size]
      omega
    unfold f primitive5
    rw [e, period_dvd p (show a ∣ (N:ℤ) by rw [size]; exact dvd_mul_left _ _) x]
  have zero := Weyl.sum_translate N f per k
  unfold General.C cross
  rw [Weyl.total_sum]
  refine Eq.trans ?_ (sub_eq_zero.mpr zero)
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  unfold f
  rw [period_dvd p ak x,add_right_comm (x:ℤ) k h,zero_mul,zpow_zero,mul_one]
  unfold signed g
  rw [map_mul,map_intCast,telescope _ k hk,Int.cast_sub]
  ring

/-- The common upper bound for both restricted columns of Theorem 3. -/
theorem three_upper {q S : ℕ} (_hp : q.Prime) (hq : 7 ≤ q)
    (hs : Squarefree S) (hd : 30 ∣ S) (hc : q.Coprime S) :
    ∃ U V, Valid P (Q q S) 1 1 (q*S*3) U V ∧
      (∀ x, P x → U x ≠ 0) ∧ (∀ x, Q q S x → V x ≠ 0) ∧
      Full.Flat U ∧ Full.Flat V ∧ Full.RationalRatios U ∧ Full.RationalRatios V := by
  obtain ⟨T,rfl⟩ := hd
  let N := q*(30*T)*3
  let a := (q:ℤ)*(30*T)
  have size : (N:ℤ) = 3*a := by unfold N a; push_cast; ring
  have co : IsCoprime ((q:ℤ)*(6*T)) 5 := by
    have e : (q*(6*T)).Coprime 5 := by
      exact Nat.Coprime.mul_left (Nat.Coprime.of_dvd_right (by omega : 5 ∣ 30*T) hc)
        (Nat.coprime_of_squarefree_mul (by rwa [show 6*T*5 = 30*T by omega]))
    exact_mod_cast e.isCoprime
  have nt : 0 < T := by have := hs.ne_zero; omega
  have lt : 30*q ≤ q*(30*T) := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left q (by omega)
  have hn : 0 < N := by unfold N; omega
  have d6 : 6 ∣ a := ⟨q*5*T, by unfold a; ring⟩
  have dn : a ∣ (N:ℤ) := by rw [size]; exact dvd_mul_left _ _
  have ps : Function.Periodic (signed q T) a := signed_per q T
  have mixed (h d : ℤ) (lo : -2 ≤ d) (hi : d ≤ 2) :
      General.C N uniform (signed q T) h d = 0 := by
    by_cases hz : d = 0
    · subst d
      exact signed_zero (by rw [size]; unfold a; ring) co h
    rw [cross_series hn]
    apply cancel hn size _ _ d (by omega)
    intro x
    dsimp only
    rw [period_dvd uniform_per d6 x,add_right_comm x a h,ps (x+h)]
  have diagonal (d : ℤ) (lo : -2 ≤ d) (hi : d ≤ 2) (nd : d ≠ 0) :
      General.C N (signed q T) (signed q T) 0 d = 0 := by
    rw [cross_series hn]
    apply cancel hn size _ _ d (by omega)
    intro x
    dsimp only
    rw [add_zero,add_zero,ps x]
  obtain ⟨u,v,nu,nv,t⟩ := assemble hn (dvd_trans d6 dn) hq hc (by unfold N; omega)
    (period_dvd ps dn) (signed_live q T) mixed diagonal (by unfold N; omega)
  have vals (x : ℤ) : uniform x = 0 ∨ uniform x = 1 ∨ uniform x = -1 := by
    unfold uniform
    split <;> simp
  exact ⟨_,_,t,fun x hx => mul_ne_zero ((uniform_live _).mpr hx) nu,
    fun x hx => mul_ne_zero ((signed_live q T _).mpr hx) nv,
    Full.flat_scaled u (signs_flat vals), Full.flat_scaled v (signs_flat (signed_values q T)),
    Full.ratios nu (signs_int vals), Full.ratios nv (signs_int (signed_values q T))⟩

end QS.Primes
