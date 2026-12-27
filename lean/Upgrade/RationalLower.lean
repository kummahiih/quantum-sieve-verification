import Upgrade.Primes
import Upgrade.Rational
import Upgrade.Lattice

/-! Recover the integer kernel from the actual mixed comparisons.
Use the direction h ≡ q-3 (mod 6), so the first crossing ends at q.
When h = -2 this is the reflection of the +2 test in §8. -/
noncomputable section
namespace QS.Primes
open Alternation SupportFourier Finset
open scoped ComplexConjugate

variable {q T L S : ℕ} {U V : ℤ → ℂ}

private lemma rows (T L : ℕ) (f : ℕ → ℂ) :
    total (L*T) f = ∑ t ∈ range L, ∑ j ∈ range T, f (j+T*t) := by
  induction L with
  | zero => simp [total]
  | succ k ih =>
    rw [Nat.succ_mul, total_add, ih, sum_range_succ, Weyl.total_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [mul_comm k, add_comm]

lemma mesh_root {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    root (m*n) ^ m = QS.Lattice.zeta n := by
  unfold root QS.Lattice.zeta QS.phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  have nz : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have ny : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

lemma clear_ratios (s : Finset ℕ) (g : ℕ → ℂ)
    (hg : ∀ i, ∃ r : ℚ, g i = (r : ℂ)) :
    ∃ (M : ℂ) (c : ℕ → ℤ), M ≠ 0 ∧ ∀ i ∈ s, M*g i = (c i : ℂ) := by
  choose r hr using hg
  let D := ∏ i ∈ s, (r i).den
  have pos : D ≠ 0 := prod_ne_zero_iff.mpr (fun _ _ => Rat.den_ne_zero _)
  let c (i : ℕ) := ((D / (r i).den : ℕ) : ℤ)*(r i).num
  refine ⟨D,c,by exact_mod_cast pos,?_⟩
  intro i hi
  have hd : (r i).den ∣ D := dvd_prod_of_mem (fun j => (r j).den) hi
  have hd' : ((D / (r i).den : ℕ) : ℂ)*((r i).den : ℂ) = D := by
    exact_mod_cast Nat.div_mul_cancel hd
  rw [hr, Rat.cast_def, ← mul_div_assoc, div_eq_iff (by exact_mod_cast (r i).den_ne_zero)]
  unfold c
  rw [Int.cast_mul, Int.cast_natCast, mul_right_comm, hd']

private lemma cross_residue (hco : q.Coprime 6) (r : ℕ) (hr : r < 6*q)
    (rr : r%6 = 3) (h : ℤ) (off : (r : ℤ)+h = q)
    (i : ℕ) (a : P i) (b : Q q S (i+h)) : i%(6*q) = r := by
  have d : (6 : ℤ) ∣ (i : ℤ)-r := by unfold P at a; omega
  have e : (q : ℤ) ∣ (i : ℤ)-r := by
    rw [show (i : ℤ)-r = (i+h) - (r+h) by ring,off]
    exact dvd_sub b.1 (dvd_refl _)
  have both : (↑(6*q : ℕ) : ℤ) ∣ (i : ℤ)-r := by
    exact (hco.symm.isCoprime.mul_dvd d e)
  have mod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd both)
  rw [← Int.natCast_emod, ← Int.natCast_emod, Nat.mod_eq_of_lt hr] at mod
  exact_mod_cast mod

private lemma dest_coprime (q T j t : ℕ) (h : Nat.Coprime (q*(1+6*(j+T*t))) (6*T)) :
    Nat.Coprime (1+6*j) T := by
  have c := (Nat.coprime_mul_iff_right.mp (Nat.coprime_mul_iff_left.mp h).2).2
  rw [show 1+6*(j+T*t) = 1+6*j+T*(6*t) by ring, Nat.coprime_add_mul_left_left] at c
  exact c

/-- All five equations are transferred with a single common nonzero scale. -/
theorem integer_crossings (hq : 7 ≤ q) (hT : 0 < T) (hL : 0 < L)
    (co : q.Coprime (6*T)) (t : Valid P (Q q (6*T)) 1 1 (L*(q*(6*T))) U V)
    (u : ∀ i, P i → U i ≠ 0) (v : ∀ i, Q q (6*T) i → V i ≠ 0)
    (fu : Full.RationalRatios U) (fv : Full.RationalRatios V) :
    ∃ c, QS.Lattice.K T 1 L c ∧ c 0 0 ≠ 0 := by
  have cop := (Nat.coprime_mul_iff_right.mp co).1
  have one : q%6 = 1 ∨ q%6 = 5 := by
    have e2 : ¬2 ∣ q := by
      intro h
      have := ((cop.of_dvd_left h).of_dvd_right (by decide : 2 ∣ 6))
      exact (by decide : ¬Nat.Coprime 2 2) this
    have e3 : ¬3 ∣ q := by
      intro h
      have := ((cop.of_dvd_left h).of_dvd_right (by decide : 3 ∣ 6))
      exact (by decide : ¬Nat.Coprime 3 3) this
    omega
  let r := if q%6 = 1 then q+2 else q-2
  let h : ℤ := q-(r : ℤ)
  have rr : r%6 = 3 := by unfold r; split <;> omega
  have hr : r < 6*q := by unfold r; split <;> omega
  have off : (r : ℤ)+h = q := by unfold h; omega
  have hh : -2 ≤ h ∧ h ≤ 2 := by unfold h r; split <;> omega
  let I (k : ℕ) : ℤ := ↑(6*q*k+r : ℕ)
  let g (k : ℕ) := U (I k) * conj (V (I k+h))
  have dest (k : ℕ) : I k + h = ↑(q*(1+6*k) : ℕ) := by
    unfold I
    push_cast
    rw [add_assoc, off]
    ring
  have liveU : U (I 0) ≠ 0 := u _ (by simp [I,P]; omega)
  have liveV : V (I 0+h) ≠ 0 := by
    apply v
    rw [dest]
    simpa [Q] using co
  have live : g 0 ≠ 0 := mul_ne_zero liveU (by simpa using liveV)
  have isRat (i : ℕ) : ∃ w : ℚ, g i / g 0 = (w : ℂ) := by
    obtain ⟨a,ha⟩ := fu (I i) _ liveU
    obtain ⟨b,hb⟩ := fv (I i+h) _ liveV
    refine ⟨a*b,?_⟩
    unfold g
    rw [mul_div_mul_comm, ← map_div₀, ha, hb, Rat.cast_mul, map_ratCast]
  obtain ⟨M,c,_,cm⟩ := clear_ratios (range (L*T)) (fun i => g i / g 0) isRat
  rename_i nz
  refine ⟨fun t j => c (j+T*t), ?_, ?_⟩
  · intro d lo hi
    let m := 6*q
    let N := m*(L*T)
    let f (i : ℕ) := U i * conj (V (i+h)) * root N ^ (d*i)
    have zero := t.mixed h d (by omega) (by omega) (by omega) (by omega)
    rw [show L*(q*(6*T)) = N by unfold N m; ring] at zero
    change total (m*(L*T)) f = 0 at zero
    have absent (i : ℕ) (_ : i < m*(L*T)) (outside : i%m ≠ r) : f i = 0 := by
      by_cases a : U i = 0
      · simp [f,a]
      have b : V (i+h) = 0 := by
        by_contra hb
        exact outside (cross_residue cop r hr rr h off i (t.left _ a) (t.right _ hb))
      simp [f,b]
    rw [one_residue m (L*T) r f hr absent, rows] at zero
    have z := mesh_root (show 0 < m by unfold m; omega) (Nat.mul_pos hL hT)
    have wn : root N ≠ 0 := Complex.exp_ne_zero _
    have denom := mul_ne_zero live (zpow_ne_zero (d*r) wn)
    let b := M / (g 0 * root N ^ (d*r))
    refine Eq.trans ?_ (show b * (∑ t ∈ range L, ∑ j ∈ range T, f (m*(j+T*t)+r)) = 0 by
      rw [zero, mul_zero])
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [Finset.mul_sum]
    unfold QS.Lattice.J QS.Lattice.coset
    rw [Finset.sum_filter]
    apply sum_congr rfl
    intro j hj
    have bound : j+T*k < L*T := by
      have h := site_lt T L k j (mem_range.mp hk) (mem_range.mp hj)
      rwa [add_comm, mul_comm L T]
    split
    · rw [← cm _ (mem_range.mpr bound), ← z]
      have exp : d * (↑(m*(j+T*k)+r : ℕ) : ℤ) = d*r + m*((↑(j+T*k : ℕ) : ℤ)*d) := by
        push_cast; ring
      change M * (g _ / g 0) * _ = b * (g _ * root N ^ (d * (↑(m*(j+T*k)+r : ℕ) : ℤ)))
      rw [exp, zpow_add₀ wn, zpow_mul _ (m : ℤ), zpow_natCast]
      unfold b
      field_simp
      rfl
    · rename_i no
      have vv : V (I (j+T*k)+h) = 0 := by
        by_contra hv
        have hcop := (t.right _ hv).2
        rw [dest, Int.natAbs_natCast] at hcop
        exact no (dest_coprime q T j k hcop)
      change 0 = b * (U (I _) * conj (V (I (j+T*k)+h)) * _)
      rw [vv,map_zero,mul_zero,zero_mul,mul_zero]
  · have eq := cm 0 (mem_range.mpr (Nat.mul_pos hL hT))
    rw [div_self live, mul_one] at eq
    simpa using (show c 0 ≠ 0 by exact_mod_cast (eq ▸ nz : (c 0 : ℂ) ≠ 0))

theorem rational_lower (hs : Squarefree S) (hdiv : 30 ∣ S) (_hp : q.Prime)
    (hq : 7 ≤ q) (hco : q.Coprime S) (hL : 0 < L) (U V : ℤ → ℂ)
    (t : Valid P (Q q S) 1 1 (q*S*L) U V)
    (u : ∀ i, P i → U i ≠ 0) (v : ∀ i, Q q S i → V i ≠ 0)
    (fu : Full.RationalRatios U) (fv : Full.RationalRatios V) : 3 ≤ L := by
  rw [mul_comm (q*S)] at t
  obtain ⟨T,rfl⟩ := dvd_trans (by decide : 6 ∣ 30) hdiv
  have sf := squarefree_mul_iff.mp hs
  have hT : 0 < T := by have := sf.2.2.ne_zero; omega
  have co := (Nat.coprime_of_squarefree_mul hs).symm
  obtain ⟨c,k,nz⟩ := integer_crossings hq hT hL hco t u v fu fv
  have mem : 0 ∈ QS.Lattice.J T 1 := by simp [QS.Lattice.J,QS.Lattice.coset,hT]
  by_contra! h
  rcases (show L = 1 ∨ L = 2 by omega) with rfl|rfl
  · exact nz ((QS.Lattice.K_one 1 hT sf.2.2 co c).mp k 0 (by simp) 0 mem)
  · exact nz ((QS.Lattice.K_two 1 hT sf.2.2 co c).mp k 0 (by simp) 0 mem)

end QS.Primes
