import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring

/-!
The squarefree crossing kernel of §8. Vanishing at one primitive root
propagates first to its conjugates, then to every frequency coprime to
the block count. Removing a bad prime uses a vanishing local geometric
sum. This argument avoids assuming any cyclotomic basis.
-/
noncomputable section
namespace QS.Lattice
open Finset Polynomial
variable {L T a b p r d : ℕ} {z : ℂ}

def coset (T a b : ℕ) := (range T).filter (fun j => Nat.Coprime (a+b*j) T)

def fourier (T a b L : ℕ) (c : ℕ → ℕ → ℤ) (z : ℂ) (d : ℕ) :=
  ∑ t ∈ range L, ∑ j ∈ coset T a b, (c t j:ℂ) * z ^ ((j+T*t)*d)

def poly (T a b L : ℕ) (c : ℕ → ℕ → ℤ) : ℚ[X] :=
  ∑ t ∈ range L, ∑ j ∈ coset T a b, (c t j:ℚ[X]) * X ^ (j+T*t)

theorem eval_poly (T a b L : ℕ) (c : ℕ → ℕ → ℤ) (z : ℂ) (d : ℕ) :
    aeval (z^d) (poly T a b L c) = fourier T a b L c z d := by
  simp only [poly, fourier, map_sum, map_mul, map_intCast, map_pow, aeval_X, ← pow_mul,
    Nat.mul_comm d]

theorem conjugates (hL : 0 < L) (hT : 0 < T) (hz : IsPrimitiveRoot z (L*T))
    (c : ℕ → ℕ → ℤ) (zero : fourier T a b L c z 1 = 0) (hd : Nat.Coprime d (L*T)) :
    fourier T a b L c z d = 0 := by
  rw [← eval_poly, pow_one, ← minpoly.dvd_iff,
    ← cyclotomic_eq_minpoly_rat hz (Nat.mul_pos hL hT)] at zero
  rw [← eval_poly, ← minpoly.dvd_iff,
    ← cyclotomic_eq_minpoly_rat (hz.pow_of_coprime d hd) (Nat.mul_pos hL hT)]
  exact zero

theorem geom {x : ℂ} (n : ℕ) (hx : x^n = 1) (hne : x ≠ 1) :
    ∑ i ∈ range n, x^i = 0 :=
  (mul_eq_zero.mp ((geom_sum_mul _ _).trans (sub_eq_zero.mpr hx))).resolve_right
    (sub_ne_zero.mpr hne)

/-- Remove p from the gcd of the frequency and the period by
adding a nonzero multiple of the complementary factor. -/
theorem smaller (hp : Nat.Prime p) (hT : 0 < T) (h : T = p*r)
    (sf : Squarefree T) (hd : p ∣ d) (hc : Nat.Coprime p (b*L))
    {i : ℕ} (hi : 0 < i) (hpi : i < p) :
    Nat.gcd (d + b*(L*r)*i) T < Nat.gcd d T := by
  have pr : Nat.Coprime p r := Nat.coprime_of_squarefree_mul (h ▸ sf)
  have pi : Nat.Coprime p i := hp.coprime_iff_not_dvd.mpr
    (fun e => (Nat.not_le_of_lt hpi) (Nat.le_of_dvd hi e))
  have pnew : Nat.Coprime p (d + b*(L*r)*i) := by
    rw [hp.coprime_iff_not_dvd, ← Nat.dvd_add_iff_right hd, ← hp.coprime_iff_not_dvd,
      ← mul_assoc b L r]
    exact (hc.mul_right pr).mul_right pi
  let g := Nat.gcd (d+b*(L*r)*i) T
  have gr : g ∣ r := by
    have gp : Nat.Coprime g p := pnew.symm.of_dvd_left (Nat.gcd_dvd_left _ _)
    apply gp.dvd_of_dvd_mul_left
    rw [← h]
    exact Nat.gcd_dvd_right _ _
  have gstep : g ∣ b*(L*r)*i := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right gr _) _) _
  have gd : g ∣ d := (Nat.dvd_add_iff_left gstep).mpr (Nat.gcd_dvd_left _ _)
  have sub : g ∣ Nat.gcd d T := Nat.dvd_gcd gd (Nat.gcd_dvd_right _ _)
  refine lt_of_le_of_ne (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hT) sub) ?_
  intro eq
  have pd : p ∣ Nat.gcd d T := Nat.dvd_gcd hd ⟨r,h⟩
  rw [← eq] at pd
  exact hp.coprime_iff_not_dvd.mp pnew (pd.trans (Nat.gcd_dvd_left _ _))

theorem prime_sum (hL : 0 < L) (hT : 0 < T) (hz : IsPrimitiveRoot z (L*T))
    (h : T = p*r) (hp : Nat.Prime p) (c : ℕ → ℕ → ℤ) (a d : ℕ) :
    ∑ i ∈ range p, z ^ (a*(L*r)*i) * fourier T a b L c z (d + b*(L*r)*i) = 0 := by
  have hpz : IsPrimitiveRoot (z^(L*r)) p :=
    IsPrimitiveRoot.pow (Nat.mul_pos hL hT) hz (by rw [h]; ring)
  simp only [fourier, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  have co : Nat.Coprime p (a+b*j) :=
    ((Finset.mem_filter.mp hj).2.symm).of_dvd_left ⟨r,h⟩
  let k := a+b*(j+T*t)
  have no : ¬ p ∣ k := by
    have div : p ∣ b*(T*t) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ⟨r,h⟩ _) _
    unfold k
    rw [mul_add, ← add_assoc, ← Nat.dvd_add_iff_left div]
    exact hp.coprime_iff_not_dvd.mp co
  have g : ∑ i ∈ range p, ((z^(L*r))^k)^i = 0 :=
    geom p (by rw [← pow_mul, mul_comm k, pow_mul, hpz.pow_eq_one, one_pow])
      (fun e => no ((hpz.pow_eq_one_iff_dvd k).mp e))
  rw [← mul_zero ((c t j:ℂ) * z ^ ((j+T*t)*d)), ← g, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm, mul_assoc (c t j:ℂ), ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  unfold k
  ring_nf

theorem propagate (hL : 0 < L) (hT : 0 < T) (hz : IsPrimitiveRoot z (L*T))
    (sf : Squarefree T) (hc : Nat.Coprime T (b*L)) (c : ℕ → ℕ → ℤ)
    (zero : fourier T a b L c z 1 = 0) (hd : Nat.Coprime d L) :
    fourier T a b L c z d = 0 := by
  generalize eq : Nat.gcd d T = n
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    by_cases one : n = 1
    · exact conjugates hL hT hz c zero (Nat.coprime_mul_iff_right.mpr ⟨hd,eq.trans one⟩)
    obtain ⟨p,hp,pn⟩ := Nat.exists_prime_and_dvd one
    rw [← eq] at pn
    have pd := pn.trans (Nat.gcd_dvd_left _ _)
    have pt := pn.trans (Nat.gcd_dvd_right _ _)
    obtain ⟨r,h⟩ := pt
    have s := prime_sum (b:=b) hL hT hz h hp c a d
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hp.pos)] at s
    · simpa using s
    · intro i hi ne
      have sub := smaller hp hT h sf pd (hc.of_dvd_left ⟨r,h⟩) (by omega)
        (Finset.mem_range.mp hi)
      have hd' : Nat.Coprime (d + b*(L*r)*i) L := by
        rw [show b*(L*r)*i = (b*r*i)*L by ring, Nat.coprime_add_mul_right_left]
        exact hd
      rw [ih _ (sub.trans_eq eq) hd' rfl, mul_zero]

abbrev J (T a : ℕ) := coset T a 6
abbrev D (T a L : ℕ) := fourier T a 6 L

/-- Fourier inversion on the j coordinate restricted to the actual J. -/
theorem isolate (hT : 0 < T) {u : ℂ} (hu : IsPrimitiveRoot u T)
    (f : ℕ → ℂ) (zero : ∀ i : ℕ, ∑ j ∈ J T a, f j * (u^j)^i = 0)
    {k : ℕ} (hk : k ∈ J T a) : f k = 0 := by
  have nz : u ≠ 0 := hu.ne_zero hT.ne'
  have sum : ∑ i ∈ range T, (∑ j ∈ J T a, f j * (u^j)^i) / (u^k)^i = 0 := by
    simp [zero]
  have form (i : ℕ) : (∑ j ∈ J T a, f j * (u^j)^i) / (u^k)^i = ∑ j ∈ J T a, f j * (u^j / u^k)^i := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply sum_congr rfl
    intro j _
    rw [div_pow, div_eq_mul_inv, mul_assoc]
  simp_rw [form] at sum
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem k hk] at sum
  · have nt : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    simpa [div_self (pow_ne_zero k nz), nt] using sum
  · intro j hj ne
    rw [← Finset.mul_sum]
    have root : (u^j / u^k)^T = 1 := by
      rw [div_pow, ← pow_mul, mul_comm j, pow_mul, hu.pow_eq_one, one_pow, ← pow_mul,
        mul_comm k, pow_mul, hu.pow_eq_one, one_pow, div_one]
    have distinct : u^j / u^k ≠ 1 := by
      intro one
      exact ne (hu.pow_inj (mem_range.mp (mem_filter.mp hj).1)
        (mem_range.mp (mem_filter.mp hk).1) ((div_eq_one_iff_eq (pow_ne_zero k nz)).mp one))
    rw [geom T root distinct, mul_zero]

theorem column (hL : 0 < L) (hT : 0 < T) (hz : IsPrimitiveRoot z (L*T))
    (sf : Squarefree T) (hc : Nat.Coprime T (6*L)) (c : ℕ → ℕ → ℤ)
    (zero : D T a L c z 1 = 0) (hd : Nat.Coprime d L)
    {k : ℕ} (hk : k ∈ J T a) :
    ∑ t ∈ range L, (c t k:ℂ) * (z^T)^(t*d) = 0 := by
  let f (j : ℕ) := (∑ t ∈ range L, (c t j:ℂ) * (z^T)^(t*d)) * z^(j*d)
  have zero' (i : ℕ) : ∑ j ∈ J T a, f j * ((z^L)^j)^i = 0 := by
    have co : Nat.Coprime (d+i*L) L := (Nat.coprime_add_mul_right_left _ _ _).mpr hd
    rw [← propagate hL hT hz sf hc c zero co, fourier, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    unfold f
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    rw [mul_assoc, mul_assoc, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
      show (j+T*t)*(d+i*L) = T*(t*d)+(j*d+L*j*i) + L*T*(i*t) by ring,
      pow_add _ _ (L*T*(i*t)), pow_mul z (L*T), hz.pow_eq_one, one_pow, mul_one]
    ring_nf
  have hu : IsPrimitiveRoot (z^L) T := IsPrimitiveRoot.pow (Nat.mul_pos hL hT) hz rfl
  have zf := isolate hT hu f zero' hk
  exact (mul_eq_zero.mp zf).resolve_right (pow_ne_zero _ (hz.ne_zero (Nat.mul_pos hL hT).ne'))

/-- Equation (8), using the ordinary positive complex root and all five
signed frequencies. Only entries in the indicated ranges are relevant. -/
def zeta (n : ℕ) := Complex.exp (2 * Real.pi * Complex.I / (n:ℂ))

theorem primitive (hL : 0 < L) (hT : 0 < T) : IsPrimitiveRoot (zeta (L*T)) (L*T) :=
  Complex.isPrimitiveRoot_exp _ (Nat.mul_pos hL hT).ne'

def K (T a L : ℕ) (c : ℕ → ℕ → ℤ) :=
  ∀ d : ℤ, -2 ≤ d → d ≤ 2 →
    ∑ t ∈ range L, ∑ j ∈ J T a,
      (c t j:ℂ) * zeta (L*T) ^ (((j+T*t:ℕ):ℤ)*d) = 0

def Zero (T a L : ℕ) (c : ℕ → ℕ → ℤ) :=
  ∀ t ∈ range L, ∀ j ∈ J T a, c t j = 0

theorem test {c : ℕ → ℕ → ℤ} (h : K T a L c) (d : ℕ) (hd : d ≤ 2) :
    D T a L c (zeta (L*T)) d = 0 := by
  simpa only [D, fourier, ← Nat.cast_mul, zpow_natCast] using h d (by omega) (by omega)

theorem zero_mem {c : ℕ → ℕ → ℤ} (h : Zero T a L c) : K T a L c := by
  intro d _ _
  apply Finset.sum_eq_zero
  intro t ht
  apply Finset.sum_eq_zero
  intro j hj
  rw [h t ht j hj, Int.cast_zero, zero_mul]

theorem one_column (hT : 0 < T) (hz : IsPrimitiveRoot z (1*T))
    (sf : Squarefree T) (hc : Nat.Coprime T 6) (c : ℕ → ℕ → ℤ)
    (zero : D T a 1 c z 1 = 0) {j : ℕ} (hj : j ∈ J T a) : c 0 j = 0 := by
  have e := column (by decide) hT hz sf (by simpa using hc) c zero
    (by decide : Nat.Coprime 1 1) hj
  simpa using e

theorem K_one (a : ℕ) (hT : 0 < T) (sf : Squarefree T) (hc : Nat.Coprime T 6)
    (c : ℕ → ℕ → ℤ) : K T a 1 c ↔ Zero T a 1 c := by
  refine ⟨?_,zero_mem⟩
  intro k t ht j hj
  obtain rfl : t = 0 := by have := mem_range.mp ht; omega
  exact one_column hT (primitive (by decide) hT) sf hc c (test k 1 (by decide)) hj

theorem K_two (a : ℕ) (hT : 0 < T) (sf : Squarefree T) (hc : Nat.Coprime T 6)
    (c : ℕ → ℕ → ℤ) : K T a 2 c ↔ Zero T a 2 c := by
  refine ⟨?_,zero_mem⟩
  intro k t ht j hj
  let z := zeta (2*T)
  have hz : IsPrimitiveRoot z (2*T) := primitive (by decide) hT
  have two : 0 < 2*T := by omega
  have hp : IsPrimitiveRoot (z^T) 2 := IsPrimitiveRoot.pow two hz (Nat.mul_comm _ _)
  have minus : z^T = -1 := by
    have e : (z^T-1)*(z^T+1) = 0 := by
      rw [show (z^T-1)*(z^T+1) = (z^T)^2-1 by ring, hp.pow_eq_one, sub_self]
    have n : z^T ≠ 1 := by simpa using hp.pow_ne_one_of_pos_of_lt (by decide : (1:ℕ) ≠ 0) (by decide)
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr n))
  have cop := hc.mul_right (hc.of_dvd_right (by decide : 2 ∣ 6))
  have odd := column (by decide) hT hz sf cop c (test k 1 (by decide))
    (by decide : Nat.Coprime 1 2) hj
  have diff : c 0 j - c 1 j = 0 := by
    rw [show z^T = -1 from minus] at odd
    have e : (c 0 j : ℂ) - c 1 j = 0 := by
      simpa [sum_range_succ, sub_eq_add_neg] using odd
    exact_mod_cast e
  let b (_ j : ℕ) := c 0 j + c 1 j
  have hz' : IsPrimitiveRoot (z^2) (1*T) := IsPrimitiveRoot.pow two hz (by simp)
  have even : D T a 1 b (z^2) 1 = 0 := by
    have e : D T a 2 c z 2 = 0 := test k 2 (by decide)
    rw [← e]
    simp only [D, fourier, sum_range_succ, sum_range_zero, zero_add, mul_zero, add_zero, mul_one,
      ← Finset.sum_add_distrib, b, Int.cast_add]
    apply Finset.sum_congr rfl
    intro i _
    rw [← pow_mul, mul_comm 2, add_mul, add_mul i T, pow_add, mul_comm T, hz.pow_eq_one, mul_one]
  have sum : c 0 j + c 1 j = 0 := one_column hT hz' sf hc b even hj
  have := mem_range.mp ht
  rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> omega

/-- The nonzero two residues modulo 3 determine the two differences
of the three entries. -/
theorem triple {q : ℂ} (hq : IsPrimitiveRoot q 3) (f : ℕ → ℤ)
    (one : ∑ t ∈ range 3, (f t:ℂ)*q^(t*1) = 0)
    (two : ∑ t ∈ range 3, (f t:ℂ)*q^(t*2) = 0) :
    f 0 = f 1 ∧ f 0 = f 2 := by
  have ne : q ≠ 1 := by
    simpa using hq.pow_ne_one_of_pos_of_lt (by decide : (1:ℕ) ≠ 0) (by decide)
  have rel : 1+q+q^2 = 0 := by simpa [sum_range_succ] using geom 3 hq.pow_eq_one ne
  have pow4 : q^4 = q := by rw [show (4:ℕ)=3+1 by decide, pow_add, hq.pow_eq_one, one_mul, pow_one]
  have e1 : (f 0:ℂ)+(f 1:ℂ)*q+(f 2:ℂ)*q^2 = 0 := by simpa [sum_range_succ] using one
  have e2 : (f 0:ℂ)+(f 1:ℂ)*q^2+(f 2:ℂ)*q = 0 := by
    simpa [sum_range_succ, show (2:ℕ)*2=4 by decide, pow4] using two
  have e : ((f 1:ℂ)-(f 2:ℂ))*(q-q^2) = 0 := by
    rw [show ((f 1:ℂ)-(f 2:ℂ))*(q-q^2) =
      ((f 0:ℂ)+f 1*q+f 2*q^2) - ((f 0:ℂ)+f 1*q^2+f 2*q) by ring, e1,e2,sub_self]
  have nz : q ≠ q^2 := by
    intro eq
    exact (by decide : (1:ℕ) ≠ 2) (hq.pow_inj (by decide) (by decide) (by rwa [pow_one]))
  have h12 := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr nz))
  have h01 : (f 0:ℂ) = f 1 := by
    apply sub_eq_zero.mp
    rw [show (f 0:ℂ)-f 1 = ((f 0:ℂ)+f 1*q+f 2*q^2) - (f 1:ℂ)*(1+q+q^2)
      by rw [h12]; ring, e1,rel,mul_zero,sub_self]
  exact ⟨by exact_mod_cast h01, by exact_mod_cast h01.trans h12⟩

theorem K_three (a : ℕ) (hT : 0 < T) (sf : Squarefree T) (hc : Nat.Coprime T 6)
    (c : ℕ → ℕ → ℤ) :
    K T a 3 c ↔ ∃ v : ℕ → ℤ, (∑ j ∈ J T a, v j) = 0 ∧
      ∀ t ∈ range 3, ∀ j ∈ J T a, c t j = v j := by
  let z := zeta (3*T)
  have hz : IsPrimitiveRoot z (3*T) := primitive (by decide) hT
  have hp : IsPrimitiveRoot (z^T) 3 := IsPrimitiveRoot.pow (by omega) hz (Nat.mul_comm _ _)
  have cop := hc.mul_right (hc.of_dvd_right (by decide : 3 ∣ 6))
  constructor
  · intro k
    have e (t : ℕ) (ht : t ∈ range 3) (j : ℕ) (hj : j ∈ J T a) : c t j = c 0 j := by
      obtain ⟨eq1, eq2⟩ := triple hp (fun t => c t j)
        (column (by decide) hT hz sf cop c (test k 1 (by decide)) (by decide) hj)
        (column (by decide) hT hz sf cop c (test k 1 (by decide)) (by decide) hj)
      have := mem_range.mp ht
      rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with rfl|rfl|rfl
      · rfl
      · exact eq1.symm
      · exact eq2.symm
    refine ⟨c 0, ?_, e⟩
    have zero := k 0 (by decide) (by decide)
    simp only [mul_zero, zpow_zero, mul_one] at zero
    have zsum : ∑ t ∈ range 3, ∑ j ∈ J T a, (c 0 j:ℂ) = 0 := by
      rw [← zero]
      apply Finset.sum_congr rfl
      intro t ht
      apply Finset.sum_congr rfl
      intro j hj
      rw [e t ht j hj]
    have sum : (∑ j ∈ J T a, (c 0 j:ℂ)) = 0 := by simpa using zsum
    exact_mod_cast sum
  · rintro ⟨v,sum,rep⟩ d lo hi
    by_cases zero : d = 0
    · subst d
      have es : ∑ j ∈ J T a, (v j:ℂ) = 0 := by exact_mod_cast sum
      apply Finset.sum_eq_zero
      intro t ht
      rw [← es]
      apply Finset.sum_congr rfl
      intro j hj
      rw [rep t ht j hj, mul_zero, zpow_zero, mul_one]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j hj
    have un : z ≠ 0 := hz.ne_zero (by omega)
    have root : ((z^T)^d)^3 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm d, zpow_mul, zpow_natCast, hp.pow_eq_one, one_zpow]
    have ne : (z^T)^d ≠ 1 := by
      intro e
      have := (hp.zpow_eq_one_iff_dvd d).mp e
      omega
    rw [← mul_zero ((v j : ℂ)*z^((j:ℤ)*d)), ← geom 3 root ne, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [rep t ht j hj]
    change (v j:ℂ) * z ^ (((j+T*t:ℕ):ℤ)*d) = _
    rw [mul_assoc, ← zpow_natCast ((z^T)^d), ← zpow_mul, ← zpow_natCast z, ← zpow_mul,
      ← zpow_add₀ un]
    push_cast
    ring_nf

/-- Theorem 4, with arbitrary squarefree period T coprime to six.
The filtering equation for J handles any integer shift a ≥ 0, including
the two possible residues 1 and 5 chosen in the paper. -/
theorem crossing_lattice (a : ℕ) (hT : 0 < T) (sf : Squarefree T) (hc : Nat.Coprime T 6)
    (c : ℕ → ℕ → ℤ) :
    (K T a 1 c ↔ Zero T a 1 c) ∧ (K T a 2 c ↔ Zero T a 2 c) ∧
    (K T a 3 c ↔ ∃ v : ℕ → ℤ, (∑ j ∈ J T a, v j) = 0 ∧
      ∀ t ∈ range 3, ∀ j ∈ J T a, c t j = v j) :=
  ⟨K_one a hT sf hc c, K_two a hT sf hc c, K_three a hT sf hc c⟩


/-- The nonvanishing needed for the flat obstruction. Frequency zero
counts units, so vanishing at a primitive root is impossible. -/
theorem ramanujan {S : ℕ} (hS : 0 < S) (sf : Squarefree S) :
    ∑ i ∈ (range S).filter (fun i => Nat.Coprime i S), (zeta S)^i ≠ 0 := by
  intro zero
  have hz : IsPrimitiveRoot (zeta S) (1*S) := by
    simpa [zeta] using Complex.isPrimitiveRoot_exp S hS.ne'
  have one : fourier S 0 1 1 (fun _ _ => 1) (zeta S) 1 = 0 := by
    simpa [fourier, coset] using zero
  have z := propagate (by decide) hS hz sf (by simp) _ one (by decide : Nat.Coprime 0 1)
  have nonempty : (coset S 0 1).Nonempty := by
    by_cases h : S = 1
    · exact ⟨0, by simp [coset,h]⟩
    · exact ⟨1, by simp [coset, show 1 < S by omega]⟩
  have n : ((coset S 0 1).card:ℂ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr nonempty).ne'
  apply n
  simpa [fourier] using z

end QS.Lattice
