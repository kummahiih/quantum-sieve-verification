import Upgrade.Primes
import Upgrade.Full
import Upgrade.Lattice

/-! The flat obstruction in §8 for arbitrary squarefree S.
Testing frequency L takes the block root back to the S-th root.
No phase choice can cancel the resulting sum over units. -/
noncomputable section
namespace QS.Primes

open SupportFourier Alternation Finset
open scoped ComplexConjugate

variable {N S L q : ℕ} {U V : ℤ → ℂ}

theorem flat_mass {x y : ℤ} (flat : Full.Flat U) (xne : U x ≠ 0) (yne : U y ≠ 0) :
    U x * bar.map (U x) = U y * bar.map (U y) := by
  rw [show bar.map = starRingEnd ℂ from rfl, Complex.mul_conj', Complex.mul_conj',
    flat x y xne yne]

theorem flat_left {m : ℕ} (h : N = 6*m) (step : 0 < L*6) (big : L*6 < N)
    (u : ∀ i, P i ↔ U i ≠ 0) (f : Full.Flat U) :
    cross N (root N) bar.map U U 0 L = 0 := by
  have g : ∑ i ∈ range m, (root N ^ (L*6))^i = 0 := by
    refine Lattice.geom m ?_ ((root_distinct (by omega : 0 < N)).2 (L*6) step big)
    rw [← pow_mul, mul_assoc, ← h, mul_comm, pow_mul, root_period (by omega), one_pow]
  let a := U 3 * bar.map (U 3)
  let F (i : ℕ) := U i * bar.map (U ((i:ℤ)+0)) * root N ^ ((L:ℤ)*i)
  have off (i : ℕ) (_ : i < 6*m) (ne : i%6 ≠ 3) : F i = 0 := by
    have e : U i = 0 := by
      by_contra v
      have := (u i).mpr v
      unfold P at this
      omega
    unfold F
    rw [e, zero_mul, zero_mul]
  change total N F = 0
  rw [h, one_residue 6 m 3 F (by decide) off, Weyl.total_sum,
    ← mul_zero (a * root N ^ (L*3)), ← g, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold F
  rw [add_zero, flat_mass (y := 3) f ((u _).mp (by unfold P; omega))
    ((u _).mp (by unfold P; decide)), ← Nat.cast_mul, zpow_natCast,
    mul_assoc a, ← pow_mul, ← pow_add, show L*(6*i+3) = L*3+L*6*i by ring]

theorem block_root (hN : N = L*(q*S)) (hl : 0 < L) (hq : 0 < q) (hs : 0 < S) :
    root N ^ (L*q) = Lattice.zeta S := by
  unfold root QS.phase Lattice.zeta
  rw [← Complex.exp_nat_mul, hN]
  congr 1
  push_cast
  have nl : (L:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have nq : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have ns : (S:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp

theorem full_blocks (S L : ℕ) (f : ℕ → ℂ) (per : ∀ t i, f (t*S+i) = f i) :
    (∑ i ∈ range (L*S), f i) = (L:ℂ) * ∑ i ∈ range S, f i := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    simp only [per]

theorem flat_right (hN : N = L*(q*S)) (hl : 0 < L) (hq : 0 < q)
    (sf : Squarefree S) (co : q.Coprime S)
    (v : ∀ i, Q q S i ↔ V i ≠ 0) (f : Full.Flat V) :
    cross N (root N) bar.map V V 0 L ≠ 0 := by
  have hs : 0 < S := Nat.pos_of_ne_zero sf.ne_zero
  have h : N = q*(L*S) := by rw [hN]; ring
  have root_eq := block_root hN hl hq hs
  have z : IsPrimitiveRoot (Lattice.zeta S) S := Complex.isPrimitiveRoot_exp S hs.ne'
  have active (i : ℕ) : V (q*i:ℕ) ≠ 0 ↔ Nat.Coprime i S := by
    rw [← v]
    simp [Q, Int.natAbs_mul, Nat.coprime_mul_iff_left]
    exact fun _ => co
  have vq : V q ≠ 0 := by simpa using (active 1).mpr (by simp)
  let a := V q * bar.map (V q)
  have nz : a ≠ 0 := mul_ne_zero vq (by
    change conj (V q) ≠ 0
    simpa using vq)
  let F (i : ℕ) := V i * bar.map (V ((i:ℤ)+0)) * root N ^ ((L:ℤ)*i)
  let g (i : ℕ) := if Nat.Coprime i S then Lattice.zeta S ^ i else 0
  have per (t i : ℕ) : g (t*S+i) = g i := by
    unfold g
    rw [add_comm (t*S), pow_add, mul_comm t,
      pow_mul, z.pow_eq_one, one_pow, mul_one]
    simp only [mul_comm S t, Nat.coprime_add_mul_right_left]
  have off (i : ℕ) (_ : i < q*(L*S)) (ne : i%q ≠ 0) : F i = 0 := by
    have e : V i = 0 := by
      by_contra v'
      have dv := ((v i).mpr v').1
      exact ne (Nat.mod_eq_zero_of_dvd (by exact_mod_cast dv))
    unfold F
    rw [e, zero_mul, zero_mul]
  have eq (i : ℕ) : F (q*i+0) = a * g i := by
    rw [Nat.add_zero]
    unfold F g
    split
    · rename_i h
      rw [add_zero, flat_mass f ((active i).mpr h) vq, ← Nat.cast_mul,
        zpow_natCast, ← mul_assoc L q i, pow_mul, root_eq]
    · rename_i no
      have vi : V (q*i:ℕ) = 0 := not_ne_iff.mp (fun h => no ((active i).mp h))
      rw [vi, zero_mul, zero_mul, mul_zero]
  change total N F ≠ 0
  rw [h, one_residue q (L*S) 0 F hq off, Weyl.total_sum]
  simp only [eq, ← Finset.mul_sum]
  rw [full_blocks S L g per]
  apply mul_ne_zero nz
  apply mul_ne_zero (by exact_mod_cast hl.ne')
  simpa only [Finset.sum_filter, g] using Lattice.ramanujan hs sf

/-- Flat words cannot satisfy the comparison at d = L for L = 1 or 2. -/
theorem flat_lower (hs : Squarefree S) (hdiv : 30 ∣ S) (hp : q.Prime)
    (hq : 7 ≤ q) (hco : q.Coprime S) (hL : 0 < L) (U V : ℤ → ℂ)
    (t : Valid P (Q q S) 1 1 (q*S*L) U V)
    (u : ∀ i, P i → U i ≠ 0) (v : ∀ i, Q q S i → V i ≠ 0)
    (fu : Full.Flat U) (fv : Full.Flat V) : 3 ≤ L := by
  by_contra! h
  have sb : 30 ≤ S := Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hdiv
  have big : 6 < q*S := by
    have := Nat.mul_le_mul hq sb
    omega
  have six : 6 ∣ q*S*L := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_trans (by decide : 6 ∣ 30) hdiv) _) _
  obtain ⟨m,hm⟩ := six
  have left := flat_left (L:=L) hm (by omega)
    (by rw [mul_comm L]; exact Nat.mul_lt_mul_of_pos_right big hL)
    (fun i => ⟨u i,t.left i⟩) fu
  have right := flat_right (N:=q*S*L) (by ring) hL hp.pos hs hco
    (fun i => ⟨v i,t.right i⟩) fv
  exact right ((t.matchDiag 0 L (by omega) (by omega) (by omega) (by omega)).symm.trans left)

end QS.Primes
