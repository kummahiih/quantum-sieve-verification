import Upgrade.Circle
import LatticeFiltration.SupportInterpolation

/-! Signed interpolation on an ordered set of nodes in one turn of the circle. -/

noncomputable section
namespace QS

open SupportInterpolation
open Complex (I)

private theorem half_square (u : ℝ) : phase u * phase u = phase (2*u) := by
  rw [← phase_add, two_mul]

/-- The factor 2i is common to every off-diagonal difference. -/
theorem half_angle_difference (u v : ℝ) :
    phase (2*u) - phase (2*v) =
      2 * I * phase u * phase v * (Real.sin (u-v) : ℂ) := by
  have two : 2 * I * (Real.sin (u-v) : ℂ) = phase (u-v) - phase (v-u) := by
    rw [Complex.ofReal_sin, Complex.sin, show v-u = -(u-v) by ring]
    unfold phase
    rw [Complex.ofReal_neg]
    calc
      _ = I * I * (Complex.exp (-↑(u-v) * I) - Complex.exp (↑(u-v) * I)) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  have sum (x y : ℝ) : phase x * phase y = phase (x+y) := (phase_add x y).symm
  calc
    _ = phase ((u+v)+(u-v)) - phase ((u+v)+(v-u)) := by
      rw [show (u+v)+(u-v) = 2*u by ring, show (u+v)+(v-u) = 2*v by ring]
    _ = phase u * phase v * (phase (u-v) - phase (v-u)) := by
      rw [mul_sub, sum, sum, sum]
    _ = _ := by rw [← two]; ring

/-- Complex interpolation with the real signs determined by the order of the
nodes. The distinguished cut may be placed anywhere away from the nodes. -/
theorem circle_interpolation {w : ℕ} (xs : List ℤ) (z : ℤ → ℂ) (f : ℤ → ℝ)
    (len : xs.length = 2*w) (ord : xs.Pairwise (· < ·))
    (ang : ∀ x, z x = phase (2 * f x))
    (arc : ∀ x ∈ xs, ∀ y ∈ xs, x < y → f x < f y ∧ f y - f x < Real.pi) :
    ∃ μ : ℤ → ℝ,
      (∀ d : ℤ, 1 - (w : ℤ) ≤ d → d ≤ (w : ℤ) - 1 →
        (xs.map (fun x => (μ x : ℂ) * (z x)^d)).sum = 0) ∧
      ∀ (before after : List ℤ) (x : ℤ), before ++ x :: after = xs →
        (after.length % 2 = 0 → 0 < μ x) ∧ (after.length % 2 = 1 → μ x < 0) := by
  classical
  have nz (t : ℝ) : phase t ≠ 0 := Complex.exp_ne_zero _
  have sin_pos (x : ℤ) (hx : x ∈ xs) (y : ℤ) (hy : y ∈ xs) (lt : x < y) :
      0 < Real.sin (f y - f x) := by
    obtain ⟨hl,hu⟩ := arc x hx y hy lt
    exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hl) hu
  have bne : 2 * I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have ne (x : ℤ) (hx : x ∈ xs) (y : ℤ) (hy : y ∈ xs) (lt : x < y) :
      z y ≠ z x := by
    rw [ang, ang, ← sub_ne_zero, half_angle_difference]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero bne (nz _)) (nz _))
      (Complex.ofReal_ne_zero.mpr (sin_pos x hx y hy lt).ne')
  let sites : Set ℤ := {x | x ∈ xs}
  have inj : Set.InjOn z sites := by
    intro x hx y hy eq
    rcases lt_trichotomy x y with lt|rfl|gt
    · exact (ne x hx y hy lt eq.symm).elim
    · rfl
    · exact (ne y hy x hx gt eq).elim
  have distinct := ord.nodup.map_on (f := z) (fun _ hx _ hy => inj hx hy)
  let a := fun c => f (Function.invFunOn z sites c)
  have lift (x : ℤ) (hx : x ∈ xs) : a (z x) = f x :=
    congrArg f (inj.leftInvOn_invFunOn hx)
  let t := fun c => phase (a c)
  let s := fun c c' => if c = c' then (1 : ℝ) else Real.sin (a c - a c')
  have diag (c : ℂ) : s c c = 1 := ite_eq_left rfl
  have half (c : ℂ) (hc : c ∈ xs.map z) : c = phase (2 * a c) := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
    rw [lift _ hx, ← ang]
  refine ⟨fun x => realWeight (xs.map z) s (z x), ?_, ?_⟩
  · intro d lo hi
    have e := product_moments (xs.map z) w (by rw [List.length_map, len]) distinct
      (fun c hc => by rw [half c hc]; exact nz _)
      Complex.ofReal Complex.ofReal_one Complex.ofReal_mul Complex.ofReal_inv
      (2 * I) bne t s
      (fun c hc => (half_square _).trans (half c hc).symm)
      (fun c _ => diag c) (by
        intro c hc y hy hcy
        dsimp only [s, t]
        rw [ite_eq_right hcy, ← half_angle_difference, ← half c hc, ← half y hy])
      d lo hi
    rw [List.map_map] at e
    exact e
  · intro before after x eq
    have hx : x ∈ xs := by rw [← eq]; simp
    have h := List.pairwise_append.mp (eq.symm ▸ ord :
      (before ++ x :: after).Pairwise (· < ·))
    have pos : ∀ y ∈ before.map z, 0 < s (z x) y := by
      intro c hc
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
      have hy' : y ∈ xs := by rw [← eq]; simp [hy]
      have lt := h.2.2 y hy x List.mem_cons_self
      dsimp only [s]
      rw [ite_eq_right (ne _ hy' _ hx lt), lift _ hx, lift _ hy']
      exact sin_pos y hy' x hx lt
    have neg : ∀ y ∈ after.map z, s (z x) y < 0 := by
      intro c hc
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
      have hy' : y ∈ xs := by rw [← eq]; simp [hy]
      have lt := (List.pairwise_cons.mp h.2.1).1 y hy
      dsimp only [s]
      rw [ite_eq_right (ne _ hx _ hy' lt).symm, lift _ hx, lift _ hy',
          ← neg_sub, Real.sin_neg]
      exact neg_neg_of_pos (sin_pos x hx y hy' lt)
    have e := alternating_weight (before.map z) (after.map z) (z x) s (diag _) pos neg
    rw [List.length_map, ← List.map_cons, ← List.map_append, eq] at e
    exact e

/-- The lifting interval [a,a+30L) can straddle the register origin. -/
theorem interpolation {L w : ℕ} {a : ℤ} (hL : 0 < L) (xs : List ℤ)
    (len : xs.length = 2*w) (ord : xs.Pairwise (· < ·))
    (range : ∀ x ∈ xs, a ≤ x ∧ x < a + 30*(L : ℤ)) :
    ∃ μ : ℤ → ℝ,
      (∀ d : ℤ, 1 - (w : ℤ) ≤ d → d ≤ (w : ℤ) - 1 →
        (xs.map (fun x => (μ x : ℂ) * (chi L x)^d)).sum = 0) ∧
      ∀ (before after : List ℤ) (x : ℤ), before ++ x :: after = xs →
        (after.length % 2 = 0 → 0 < μ x) ∧ (after.length % 2 = 1 → μ x < 0) := by
  refine circle_interpolation xs (chi L) (fun x => Real.pi * x / (30 * L)) len ord ?_ ?_
  · intro x
    unfold chi
    congr 1
    ring
  · intro x hx y hy lt
    have pos : (0 : ℝ) < 30 * L := by positivity
    have one : (y : ℝ) - x < 30 * L := by
      exact_mod_cast (show y-x < 30*(L : ℤ) by have := range x hx; have := range y hy; omega)
    constructor
    · exact (div_lt_div_iff_of_pos_right pos).mpr
        (mul_lt_mul_of_pos_left (Int.cast_lt.mpr lt) Real.pi_pos)
    · rw [← sub_div, ← mul_sub, div_lt_iff₀ pos]
      exact mul_lt_mul_of_pos_left one Real.pi_pos

end QS
end
