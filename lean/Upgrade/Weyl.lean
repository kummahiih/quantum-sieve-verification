import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import LatticeFiltration.SupportPrice
import LatticeFiltration.SupportGram

/-!
Knill–Laflamme comparisons for a qubit. A decoder acts on the subspace
spanned by the erroneous words. Its two output coordinates are the two
logical labels, each carrying a vector in a common syndrome space.
The syndrome need not be orthogonal for distinct errors.

The second part computes the comparison of the actual cyclic Weyl
images, using the paper's ordering X^a Z^b and the v3 definition of C.
-/

noncomputable section
namespace QS.Weyl

open scoped InnerProductSpace ComplexConjugate
open Submodule
open SupportPrice SupportFourier SupportQuadrature

section Decoder

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def generator (x : ι → E) (i : ι) : span ℂ (Set.range x) :=
  ⟨x i, subset_span (Set.mem_range_self i)⟩

/-- Equality of Gram entries suffices, even if the generators satisfy
linear relations. The span of the pairs is the graph of the isometry. -/
theorem isometry_of_gram (x : ι → E) (y : ι → F)
    (h : ∀ i j, ⟪x i, x j⟫_ℂ = ⟪y i, y j⟫_ℂ) :
    ∃ D : span ℂ (Set.range x) →ₗᵢ[ℂ] F, ∀ i, D (generator x i) = y i := by
  let G := span ℂ (Set.range (fun i => (x i, y i)))
  have gr (i : ι) : (x i, y i) ∈ G := subset_span ⟨i, rfl⟩
  have preserve (a b : E × F) (ha : a ∈ G) (hb : b ∈ G) :
      ⟪a.1, b.1⟫_ℂ = ⟪a.2, b.2⟫_ℂ := by
    refine Submodule.span_induction₂
      (p := fun u v _ _ => ⟪u.1, v.1⟫_ℂ = ⟪u.2, v.2⟫_ℂ)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
    · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
      exact h i j
    · intros
      simp
    · intros
      simp
    · intro u v w _ _ _ hu hv
      simp only [Prod.fst_add, Prod.snd_add, inner_add_left, hu, hv]
    · intro u v w _ _ _ hv hw
      simp only [Prod.fst_add, Prod.snd_add, inner_add_right, hv, hw]
    · intro c u v _ _ huv
      simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_left, huv]
    · intro c u v _ _ huv
      simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, huv]
  have unique {u : E} {v w : F} (hv : (u,v) ∈ G) (hw : (u,w) ∈ G) : v = w := by
    have hm := G.sub_mem hv hw
    have he := preserve _ _ hm hm
    simpa [sub_eq_zero] using he.symm
  have exists_y (u : E) (hu : u ∈ span ℂ (Set.range x)) : ∃ v, (u,v) ∈ G := by
    induction hu using Submodule.span_induction with
    | mem _ h₁ => obtain ⟨i, rfl⟩ := h₁; exact ⟨_, gr i⟩
    | zero => exact ⟨0, G.zero_mem⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨v, hv⟩ := h₁
      obtain ⟨w, hw⟩ := h₂
      exact ⟨v+w, G.add_mem hv hw⟩
    | smul c _ _ h₁ =>
      obtain ⟨v, hv⟩ := h₁
      exact ⟨c • v, G.smul_mem c hv⟩
  let f (u : span ℂ (Set.range x)) := (exists_y u.val u.property).choose
  have gf (u : span ℂ (Set.range x)) : (u.val, f u) ∈ G :=
    (exists_y u.val u.property).choose_spec
  let T : span ℂ (Set.range x) →ₗ[ℂ] F :=
    { toFun := f
      map_add' := fun u v => unique (gf _) (G.add_mem (gf u) (gf v))
      map_smul' := fun c u => unique (gf _) (G.smul_mem c (gf u)) }
  exact ⟨T.isometryOfInner (fun u v => (preserve _ _ (gf u) (gf v)).symm),
    fun i => unique (gf (generator x i)) (gr i)⟩

/-- The diagonal Gram blocks must coincide. One mixed orientation
suffices because swapping the two errors conjugates an inner product. -/
def KL (x : ι × Bool → E) : Prop :=
  ∀ i j, ⟪x (i,true), x (j,false)⟫_ℂ = 0 ∧
    ⟪x (i,false), x (j,false)⟫_ℂ = ⟪x (i,true), x (j,true)⟫_ℂ

abbrev Output (E : Type*) [NormedAddCommGroup E] := PiLp 2 (fun _ : Bool => E)

def record (k : Bool) (v : E) : Output E := PiLp.single 2 k v

theorem record_inner (k l : Bool) (u v : E) :
    ⟪record k u, record l v⟫_ℂ = if k = l then ⟪u,v⟫_ℂ else 0 := by
  cases k <;> cases l <;> simp [record, PiLp.inner_apply, PiLp.single_apply]

/-- The logical label is restored, with the same syndrome vector for
both inputs of a given error. This definition concerns the entire
error span and permits a linearly dependent error family. -/
def Recovery (x : ι × Bool → E) : Prop :=
  ∃ (s : ι → E) (D : span ℂ (Set.range x) →ₗᵢ[ℂ] Output E),
    ∀ i k, D (generator x (i,k)) = record k (s i)

theorem kl_iff_recovery (x : ι × Bool → E) : KL x ↔ Recovery x := by
  constructor
  · intro h
    let s (i : ι) := x (i,false)
    let y (p : ι × Bool) := record p.2 (s p.1)
    have gram (p q : ι × Bool) : ⟪x p, x q⟫_ℂ = ⟪y p, y q⟫_ℂ := by
      obtain ⟨i, k⟩ := p
      obtain ⟨j, l⟩ := q
      cases k <;> cases l <;> simp only [y, s, record_inner, ite_true, Bool.false_eq_true,
        Bool.true_eq_false, ite_false]
      · rw [← inner_conj_symm, (h j i).1, map_zero]
      · exact (h i j).1
      · exact (h i j).2.symm
    obtain ⟨D, hD⟩ := isometry_of_gram x y gram
    exact ⟨s, D, fun i k => hD (i,k)⟩
  · rintro ⟨s,D,hD⟩ i j
    have e (k l : Bool) : ⟪x (i,k), x (j,l)⟫_ℂ =
        if k = l then ⟪s i, s j⟫_ℂ else 0 := by
      change ⟪generator x (i,k), generator x (j,l)⟫_ℂ = _
      rw [← D.inner_map_map, hD, hD, record_inner]
    simp [e]

/-- Orthogonality of the images of the original labels (all four
logical comparisons, without changing the error basis). -/
def OrthogonalImages (x : ι × Bool → E) : Prop :=
  ∀ i j, i ≠ j → ∀ k l, ⟪x (i,k), x (j,l)⟫_ℂ = 0

theorem orthogonal_iff (x : ι × Bool → E) (h : KL x) :
    OrthogonalImages x ↔ ∀ i j, i ≠ j → ⟪x (i,true), x (j,true)⟫_ℂ = 0 := by
  refine ⟨fun ho i j hij => ho i j hij true true, ?_⟩
  intro hv i j hij k l
  cases k <;> cases l
  · exact (h i j).2.trans (hv i j hij)
  · rw [← inner_conj_symm, (h j i).1, map_zero]
  · exact (h i j).1
  · exact hv i j hij

end Decoder

section Cyclic

/-- A shift permutes a complete period, including for negative shifts. -/
theorem sum_translate (N : ℕ) (f : ℤ → ℂ) (p : ∀ i, f (i + N) = f i) (a : ℤ) :
    (∑ i ∈ Finset.range N, f (i + a)) = ∑ i ∈ Finset.range N, f i := by
  let S (b : ℤ) := ∑ i ∈ Finset.range N, f (i + b)
  have step (b : ℤ) : S (b + 1) = S b := by
    have e := (Finset.sum_range_succ' (fun i : ℕ => f (i + b)) N).symm.trans
      (Finset.sum_range_succ (fun i : ℕ => f (i + b)) N)
    rw [Nat.cast_zero, zero_add, add_comm (N : ℤ), p b] at e
    unfold S
    refine Eq.trans ?_ (add_right_cancel e)
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    omega
  change S a = _
  induction a using Int.induction_on with
  | zero => simp [S]
  | succ n ih => exact (step n).trans ih
  | pred n ih =>
    rw [← step, sub_add_cancel]
    exact ih

theorem total_sum (N : ℕ) (f : ℕ → ℂ) :
    total N f = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Finset.sum_range_succ]

/-- The labels remain signed integer pairs, even if they induce the same
operator on a small cyclic register. -/
@[ext]
structure Label (A B : ℕ) where
  a : ℤ
  b : ℤ
  ha : -(A : ℤ) ≤ a ∧ a ≤ A
  hb : -(B : ℤ) ≤ b ∧ b ≤ B

variable {L A B : ℕ}
instance (A B : ℕ) : Fintype (Label A B) :=
  Fintype.ofInjective (fun i : Label A B =>
    (⟨(i.a + A).toNat, by have := i.ha; omega⟩,
     ⟨(i.b + B).toNat, by have := i.hb; omega⟩) : Label A B → Fin (2*A+1) × Fin (2*B+1))
    (by
      intro i j h
      have ha := congrArg (fun x => x.1.val) h
      have hb := congrArg (fun x => x.2.val) h
      dsimp at ha hb
      have := i.ha
      have := i.hb
      have := j.ha
      have := j.hb
      exact Label.ext (by omega) (by omega))

def Window (A B : ℕ) (h d : ℤ) : Prop :=
  -2 * A ≤ h ∧ h ≤ 2 * A ∧ -2 * B ≤ d ∧ d ≤ 2 * B

theorem window_iff (h d : ℤ) :
    Window A B h d ↔ ∃ i j : Label A B, j.a - i.a = h ∧ j.b - i.b = d := by
  unfold Window
  constructor
  · intro w
    let a : ℤ := if h < 0 then A else -(A : ℤ)
    let b : ℤ := if d < 0 then B else -(B : ℤ)
    have ha : -(A : ℤ) ≤ a ∧ a ≤ A := by unfold a; split <;> omega
    have hb : -(B : ℤ) ≤ b ∧ b ≤ B := by unfold b; split <;> omega
    have ha' : -(A : ℤ) ≤ a+h ∧ a+h ≤ A := by unfold a; split <;> omega
    have hb' : -(B : ℤ) ≤ b+d ∧ b+d ≤ B := by unfold b; split <;> omega
    exact ⟨⟨a,b,ha,hb⟩, ⟨a+h,b+d,ha',hb'⟩, by simp, by simp⟩
  · rintro ⟨⟨a,b,ha,hb⟩, ⟨a',b',ha',hb'⟩, rfl, rfl⟩
    dsimp
    omega

variable {r : Ray ℂ} {bar : Conjugation r} (γ : Circle bar (L : ℤ))

abbrev Register (L : ℕ) := EuclideanSpace ℂ (Fin (30*L))

/-- The y coordinate of X^a Z^b U is evaluated at x = y − a. -/
def error (U : ℤ → ℂ) (i : Label A B) : Register L :=
  WithLp.toLp 2 fun y : Fin (30*L) => U (y.val-i.a) * γ.χ (i.b * (y.val-i.a))

def family (A B : ℕ) (U V : ℤ → ℂ) (p : Label A B × Bool) : Register L :=
  error γ (if p.2 then V else U) p.1

abbrev C (U V : ℤ → ℂ) (h d : ℤ) := cross (30*L) (γ.χ 1) bar.map U V h d

theorem phase_ne_zero (n : ℤ) : γ.χ n ≠ 0 :=
  left_ne_zero_of_mul_eq_one (SupportPrice.inverse γ n)

variable (hbar : ∀ z, bar.map z = conj z)
include hbar

/-- The scalar phase multiplying C is independent of the logical words.
Its exponent carries the minus sign from the conjugated image. -/
theorem error_inner {A' B' : ℕ} (U V : ℤ → ℂ) (pU : Periodic L U) (pV : Periodic L V)
    (i : Label A' B') (j : Label A B) :
    ⟪error γ V i, error γ U j⟫_ℂ =
      γ.χ (-(i.b * (j.a - i.a))) * C γ U V (j.a - i.a) (j.b - i.b) := by
  let h := j.a - i.a
  let d := j.b - i.b
  let t (x : ℤ) := U x * bar.map (V (x+h)) * γ.χ (d*x)
  have per (x : ℤ) : t (x + (↑(30*L : ℕ) : ℤ)) = t x := by
    have a := pU x 1
    have b := pV (x+h) 1
    rw [one_mul] at a b
    have c : γ.χ (d * (x + (↑(30*L : ℕ) : ℤ))) = γ.χ (d*x) := by
      apply (γ.primitive _ _).mpr
      apply Int.emod_eq_zero_of_dvd
      exact ⟨d, by push_cast; ring⟩
    unfold t
    rw [a, add_right_comm x _ h, b, c]
  have coeff : C γ U V h d = ∑ k ∈ Finset.range (30*L), t k := by
    unfold C cross
    rw [total_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [signed_frequency]
  change _ = γ.χ (-(i.b * h)) * C γ U V h d
  rw [coeff, ← sum_translate _ _ per (-j.a), Finset.mul_sum, ← Fin.sum_univ_eq_sum_range,
    PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  let y : ℤ := k.val
  change (U (y-j.a) * γ.χ (j.b*(y-j.a))) * conj (V (y-i.a) * γ.χ (i.b*(y-i.a))) =
    γ.χ (-(i.b*h)) * t (y + -j.a)
  have arg : (y-j.a)+h = y-i.a := by unfold h; omega
  have ex : j.b*(y-j.a) + -(i.b*(y-i.a)) = -(i.b*h) + d*(y-j.a) := by
    unfold d h
    ring
  have phase := congrArg γ.χ ex
  rw [γ.add, γ.add] at phase
  unfold t
  rw [← sub_eq_add_neg, arg, map_mul, ← hbar, ← hbar, γ.conj]
  linear_combination U (y-j.a) * bar.map (V (y-i.a)) * phase

/-- The two comparison fields used by the v3 lower bounds. -/
def Comparisons (A B : ℕ) (U V : ℤ → ℂ) : Prop :=
  ∀ h d, Window A B h d → C γ U V h d = 0 ∧ C γ U U h d = C γ V V h d

theorem kl_iff_comparisons (U V : ℤ → ℂ) (pU : Periodic L U) (pV : Periodic L V) :
    KL (family γ A B U V) ↔ Comparisons γ A B U V := by
  have pair (i j : Label A B) :
      (⟪family γ A B U V (i,true), family γ A B U V (j,false)⟫_ℂ = 0 ∧
       ⟪family γ A B U V (i,false), family γ A B U V (j,false)⟫_ℂ =
         ⟪family γ A B U V (i,true), family γ A B U V (j,true)⟫_ℂ) ↔
      C γ U V (j.a-i.a) (j.b-i.b) = 0 ∧
        C γ U U (j.a-i.a) (j.b-i.b) = C γ V V (j.a-i.a) (j.b-i.b) := by
    change (⟪error γ V i, error γ U j⟫_ℂ = 0 ∧ ⟪error γ U i, error γ U j⟫_ℂ =
      ⟪error γ V i, error γ V j⟫_ℂ) ↔ _
    rw [error_inner γ hbar _ _ pU pV, error_inner γ hbar _ _ pU pU,
      error_inner γ hbar _ _ pV pV, mul_eq_zero, or_iff_right (phase_ne_zero γ _),
      mul_right_inj' (phase_ne_zero γ _)]
  constructor
  · intro hk h d hd
    obtain ⟨i,j,rfl,rfl⟩ := (window_iff h d).mp hd
    exact (pair i j).mp (hk i j)
  · intro hc i j
    exact (pair i j).mpr (hc _ _ ((window_iff _ _).mpr ⟨i,j,rfl,rfl⟩))

/-- The two families of cyclic comparison equations characterize
coherent recovery on the error span, including degenerate codes. -/
theorem recovery_iff (U V : ℤ → ℂ) (pU : Periodic L U) (pV : Periodic L V) :
    Recovery (family γ A B U V) ↔ Comparisons γ A B U V :=
  (kl_iff_recovery _).symm.trans (kl_iff_comparisons γ hbar U V pU pV)

theorem tests_recovery {U V : ℤ → ℂ} (tests : Tests γ A B U V) :
    Recovery (family γ A B U V) := by
  apply (recovery_iff γ hbar U V tests.leftPeriod tests.rightPeriod).mpr
  rintro h d ⟨lo,hi,dl,dh⟩
  exact ⟨tests.mixed h d lo hi dl dh, tests.matchDiag h d lo hi dl dh⟩

/-- Distinguishing the original errors imposes vanishing on the
*common* diagonal away from the origin. -/
theorem original_iff (U V : ℤ → ℂ) (pV : Periodic L V)
    (recov : Recovery (family γ A B U V)) :
    OrthogonalImages (family γ A B U V) ↔
    ∀ h d, Window A B h d → (h ≠ 0 ∨ d ≠ 0) → C γ V V h d = 0 := by
  rw [orthogonal_iff _ ((kl_iff_recovery _).mpr recov)]
  have pair (i j : Label A B) :
      ⟪family γ A B U V (i,true), family γ A B U V (j,true)⟫_ℂ = 0 ↔
      C γ V V (j.a-i.a) (j.b-i.b) = 0 := by
    change ⟪error γ V i, error γ V j⟫_ℂ = 0 ↔ _
    rw [error_inner γ hbar V V pV pV, mul_eq_zero, or_iff_right (phase_ne_zero γ _)]
  constructor
  · intro ho h d hd ne
    obtain ⟨i,j,rfl,rfl⟩ := (window_iff h d).mp hd
    exact (pair i j).mp (ho i j (by rintro rfl; simp at ne))
  · intro hc i j ne
    apply (pair i j).mpr
    apply hc _ _ ((window_iff _ _).mpr ⟨i,j,rfl,rfl⟩)
    by_contra! h
    apply ne
    exact Label.ext (by omega) (by omega)

/-- Normalization and masks are kept separate from decoding. -/
theorem tests_iff (U V : ℤ → ℂ) :
    Tests γ A B U V ↔
      Periodic L U ∧ Periodic L V ∧
      (∀ x, U x ≠ 0 → x % 6 = 3) ∧
      (∀ x, V x ≠ 0 → x % 30 = 5 ∨ x % 30 = 25) ∧
      C γ U U 0 0 = 1 ∧ C γ V V 0 0 = 1 ∧
      Recovery (family γ A B U V) := by
  constructor
  · intro t
    exact ⟨t.leftPeriod, t.rightPeriod, t.leftMask, t.rightMask, t.norm,
      (t.matchDiag 0 0 (by omega) (by omega) (by omega) (by omega)).symm.trans t.norm,
      tests_recovery γ hbar t⟩
  · rintro ⟨pu,pv,mu,mv,nu,_,hr⟩
    have hc := (recovery_iff γ hbar U V pu pv).mp hr
    exact ⟨pu,pv,mu,mv,nu,fun h d l u l' u' => (hc h d ⟨l,u,l',u'⟩).1,
      fun h d l u l' u' => (hc h d ⟨l,u,l',u'⟩).2⟩

/-- At these radii, all nonzero position blocks vanish by the two masks.
Thus only the nonconstant phase moments can obstruct orthogonality. -/
theorem original_iff_phase {U V : ℤ → ℂ} (ha : A ≤ 14) (t : Tests γ A B U V) :
    OrthogonalImages (family γ A B U V) ↔
    ∀ d : ℤ, -2*B ≤ d → d ≤ 2*B → d ≠ 0 → C γ V V 0 d = 0 := by
  rw [original_iff γ hbar U V t.rightPeriod (tests_recovery γ hbar t)]
  constructor
  · intro h d lo hi nd
    exact h 0 d ⟨by omega,by omega,lo,hi⟩ (.inr nd)
  · rintro hz h d ⟨l,u,l',u'⟩ ne
    by_cases hh : h = 0
    · subst h
      exact hz d l' u' (ne.resolve_left (by simp))
    exact (SupportGram.off_shift _ _ _ U V bar.zero t.leftMask t.rightMask h d
      (by omega) (by omega) hh (t.matchDiag h d l u l' u')).2

end Cyclic

end QS.Weyl
