import Upgrade.Seven

/-! The two-period, nonflat construction for q = 7. The two crossing
rows have the same four coefficients and both change sign in the
second period. Their squared coefficients do not change sign. -/
noncomputable section
namespace QS.Seven
open SupportFourier Alternation
open scoped ComplexConjugate

lemma tau_sq : tau^2 = 1 - tau := by
  have sq : (↑(Real.sqrt 5):ℂ)^2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  unfold tau
  push_cast
  linear_combination 1/4 * sq

lemma tau_ne : tau ≠ 0 := by
  intro e
  have h := tau_sq
  simp [e] at h

lemma tau_conj : conj tau = tau := Complex.conj_ofReal _

def left (x : ℤ) : ℂ := if x % 6 = 3 then 1 else 0
def right (x : ℤ) : ℂ :=
  if x%2 ≠ 0 ∧ x%3 ≠ 0 ∧ x%5 ≠ 0 ∧ x%7 = 0 then
    (if x%420 < 210 then 1 else -1) *
      (if x%210 = 7 ∨ x%210 = 133 ∨ x%210 = 77 ∨ x%210 = 203 then 1 else -tau)
  else 0

lemma left_live (x : ℤ) : left x ≠ 0 ↔ P x := by simp [left,P]

lemma right_live (x : ℤ) : right x ≠ 0 ↔ Q x := by
  unfold right Q
  split
  · rename_i h
    rw [iff_true_intro h, iff_true]
    split <;> split <;> simp [tau_ne]
  · exact iff_of_false (fun h => h rfl) (by assumption)

lemma left_period : SupportPrice.Periodic 14 left := by
  intro x k
  unfold left
  rw [show (x+k*↑(30*14 : ℕ))%6 = x%6 by omega]

lemma right_period : SupportPrice.Periodic 14 right := by
  intro x k
  unfold right
  rw [show (x+k*↑(30*14 : ℕ))%2 = x%2 by omega,
      show (x+k*↑(30*14 : ℕ))%3 = x%3 by omega,
      show (x+k*↑(30*14 : ℕ))%5 = x%5 by omega,
      show (x+k*↑(30*14 : ℕ))%7 = x%7 by omega,
      show (x+k*↑(30*14 : ℕ))%420 = x%420 by omega,
      show (x+k*↑(30*14 : ℕ))%210 = x%210 by omega]

lemma parity_zero : parity 0 = 1 := by
  rw [parity, zero_mul]
  exact (circle 14 (by decide)).zero

lemma factorization {d : ℤ} {b : ℂ} (e : z d + z (-d) = 1 - b) :
    1 + b*z d + b*z d^2 + z d^3 = 0 := by
  have root : 1 - (1-b)*z d + z d^2 = 0 := by
    rw [← e]
    linear_combination -(inverse d)
  linear_combination (1+z d)*root

lemma mix_poly (d : ℤ) (lo : -2 ≤ d) (hi : d ≤ 2) :
    (1 - parity d) * (1 + (-tau)*z d + (-tau)*z d^2 + z d^3) = 0 := by
  rcases (show d = 0 ∨ d = 2 ∨ d = -2 ∨ d = 1 ∨ d = -1 by omega) with
    rfl | rfl | rfl | rfl | rfl
  · rw [parity_zero,sub_self,zero_mul]
  · rw [parity_two,sub_self,zero_mul]
  · rw [parity_neg,parity_two,map_one,sub_self,zero_mul]
  · rw [factorization (by rw [golden_one,sub_neg_eq_add]),mul_zero]
  · rw [factorization (by rw [neg_neg,add_comm,golden_one,sub_neg_eq_add]),mul_zero]

lemma self_poly (d : ℤ) (lo : -2 ≤ d) (hi : d ≤ 2) (nd : d ≠ 0) :
    (1 + parity d) * (1 + tau^2*z d + tau^2*z d^2 + z d^3) = 0 := by
  rcases (show d = 2 ∨ d = -2 ∨ d = 1 ∨ d = -1 by omega) with
    rfl | rfl | rfl | rfl
  · rw [factorization (by rw [golden_two,tau_sq]; ring), mul_zero]
  · rw [factorization (by rw [neg_neg,add_comm,golden_two,tau_sq]; ring), mul_zero]
  · rw [parity_one,add_neg_cancel,zero_mul]
  · rw [parity_neg,parity_one,map_neg,map_one,add_neg_cancel,zero_mul]

def mix (h : ℤ) (x : ℕ) := left x * conj (right (x+h))
def diag (x : ℕ) := right x * conj (right x)

lemma mix_row (a : ℕ) (h : ℤ) (choice : (a = 75 ∧ h = 2) ∨ (a = 9 ∧ h = -2))
    (d : ℤ) (lo : -2 ≤ d) (hi : d ≤ 2) :
    (∑ x ∈ sites a, mix h x * root 420 ^ (d*x)) = 0 := by
  rw [summation]
  apply mul_eq_zero_of_right
  refine Eq.trans ?_ (mix_poly d lo hi)
  rcases choice with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    norm_num [poly,coeff,mix,left,right,tau_conj] <;> ring

lemma diag_row (a : ℕ) (choice : a = 7 ∨ a = 77)
    (d : ℤ) (lo : -2 ≤ d) (hi : d ≤ 2) (nd : d ≠ 0) :
    (∑ x ∈ sites a, diag x * root 420 ^ (d*x)) = 0 := by
  rw [summation]
  apply mul_eq_zero_of_right
  refine Eq.trans ?_ (self_poly d lo hi nd)
  rcases choice with rfl | rfl <;>
    norm_num [poly,coeff,diag,right,tau_conj] <;> ring

lemma live_minus (x : ℕ) (lt : x < 420) (u : P x) (v : Q (x+ -2)) : x ∈ sites 9 := by
  simp only [sites, Finset.mem_insert, Finset.mem_singleton]
  unfold P at u
  unfold Q at v
  omega

lemma live_right (x : ℕ) (lt : x < 420) (q : Q x) : x ∈ sites 7 ∪ sites 77 := by
  rw [Finset.mem_union]
  have v := q
  unfold Q at v
  by_cases h : (x:ℤ)%6 = 1
  · have u : P (x+2 : ℕ) := by unfold P; omega
    have low : Q ((↑(x+2 : ℕ) : ℤ)+ -2) := by simpa using q
    have e := live_minus (x+2) (by omega) u low
    left
    simp only [sites,Finset.mem_insert,Finset.mem_singleton] at e ⊢
    omega
  · have u : P (x-2 : ℕ) := by unfold P; omega
    have low : Q ((↑(x-2 : ℕ) : ℤ)+ 2) := by rw [show (↑(x-2 : ℕ) : ℤ)+ 2 = x by omega]; exact q
    have e := live (x-2) (by omega) u low
    right
    simp only [sites,Finset.mem_insert,Finset.mem_singleton] at e ⊢
    omega

lemma mixed_zero (h d : ℤ) (hl : -2 ≤ h) (hh : h ≤ 2) (lo : -2 ≤ d) (hi : d ≤ 2) :
    cross 420 (root 420) bar.map left right h d = 0 := by
  unfold cross
  rw [Weyl.total_sum]
  let a := if h = 2 then 75 else 9
  by_cases he : h = 2 ∨ h = -2
  · have choice : (a = 75 ∧ h = 2) ∨ (a = 9 ∧ h = -2) := by unfold a; split <;> omega
    refine Eq.trans ?_ (mix_row a h choice d lo hi)
    symm
    apply Finset.sum_subset (by rcases choice with ⟨e,_⟩ | ⟨e,_⟩ <;> rw [e] <;> decide)
    intro x hx hn
    by_cases u : left x = 0
    · simp [mix,u]
    have v : right (x+h) = 0 := by
      by_contra v
      apply hn
      have l := Finset.mem_range.mp hx
      have p := (left_live _).mp u
      have q := (right_live _).mp v
      rcases choice with ⟨e,rfl⟩ | ⟨e,rfl⟩
      · rw [e]
        exact live _ l p q
      · rw [e]
        exact live_minus _ l p q
    simp [mix,v]
  · apply Finset.sum_eq_zero
    intro x _
    by_cases u : left x = 0
    · simp [u]
    have v : right (x+h) = 0 := by
      by_contra v
      have p := (left_live _).mp u
      have q := (right_live _).mp v
      unfold P at p
      unfold Q at q
      omega
    rw [v, bar.zero,mul_zero,zero_mul]

lemma right_phase (d : ℤ) (lo : -2 ≤ d) (hi : d ≤ 2) (nd : d ≠ 0) :
    cross 420 (root 420) bar.map right right 0 d = 0 := by
  unfold cross
  simp only [add_zero, Weyl.total_sum]
  have short : (∑ x ∈ sites 7 ∪ sites 77, diag x * root 420 ^ (d*x)) = 0 := by
    rw [Finset.sum_union (by decide : Disjoint (sites 7) (sites 77)),
      diag_row 7 (by decide) d lo hi nd, diag_row 77 (by decide) d lo hi nd, zero_add]
  refine Eq.trans ?_ short
  symm
  apply Finset.sum_subset (by
    intro i hi
    simp only [Finset.mem_union,sites,Finset.mem_insert,Finset.mem_singleton] at hi
    rw [Finset.mem_range]
    omega : sites 7 ∪ sites 77 ⊆ Finset.range 420)
  intro x hx hn
  have he : right x = 0 := by
    by_contra h
    exact hn (live_right x (Finset.mem_range.mp hx) ((right_live x).mp h))
  simp [diag,he]

lemma left_phase (d : ℤ) (lo : -2 ≤ d) (hi : d ≤ 2) (nd : d ≠ 0) :
    cross 420 (root 420) bar.map left left 0 d = 0 := by
  rw [root_eq]
  have nz : chi 14 (d*6) ≠ 1 := by
    intro bad
    have z : chi 14 0 = 1 := (circle 14 (by decide)).zero
    have := (chi_primitive (L:=14) (by decide) _ _).mp (bad.trans z.symm)
    omega
  apply Full.cancel (by decide : 0 < 14) left_period left_period 0 d 6 _ nz
  intro x
  have e : left (x+6) = left x := by unfold left; rw [show (x+6)%6 = x%6 by omega]
  unfold Full.term
  rw [add_zero,add_zero,e,mul_add, Full.add_chi (by decide)]
  ring

lemma self_mismatch (h d : ℤ) (hl : -2 ≤ h) (hh : h ≤ 2) (lo : -2 ≤ d) (hi : d ≤ 2)
    (off : h ≠ 0 ∨ d ≠ 0) :
    cross 420 (root 420) bar.map left left h d = 0 ∧
    cross 420 (root 420) bar.map right right h d = 0 := by
  by_cases hz : h = 0
  · subst h
    have nd := off.resolve_left (by simp)
    exact ⟨left_phase d lo hi nd, right_phase d lo hi nd⟩
  constructor
  · apply total_zero
    intro x _
    by_cases u : left x = 0
    · simp [u]
    have v : left (x+h) = 0 := by
      by_contra v
      have p := (left_live _).mp u
      have q := (left_live _).mp v
      unfold P at p q
      omega
    rw [v,bar.zero,mul_zero,zero_mul]
  · apply total_zero
    intro x _
    by_cases u : right x = 0
    · simp [u]
    have v : right (x+h) = 0 := by
      by_contra v
      have p := (right_live _).mp u
      have q := (right_live _).mp v
      unfold Q at p q
      omega
    rw [v,bar.zero,mul_zero,zero_mul]

theorem construction :
    ∃ U V, Valid P Q 1 1 420 U V ∧ (∀ x, P x → U x ≠ 0) ∧ (∀ x, Q x → V x ≠ 0) := by
  obtain ⟨u,nu,hu⟩ := Full.normalizer (by decide : 0 < 14) left_period 3 (by decide)
    ((left_live _).mpr (by unfold P; decide))
  obtain ⟨v,nv,hv⟩ := Full.normalizer (by decide : 0 < 14) right_period 7 (by decide)
    ((right_live _).mpr (by unfold Q; decide))
  refine ⟨Full.scaled u left, Full.scaled v right, ?_,
    fun x hx => mul_ne_zero ((left_live _).mpr hx) nu,
    fun x hx => mul_ne_zero ((right_live _).mpr hx) nv⟩
  refine ⟨fun x k => by unfold Full.scaled; rw [left_period x k],
    fun x k => by unfold Full.scaled; rw [right_period x k],
    fun x h => (left_live x).mp (left_ne_zero_of_mul h),
    fun x h => (right_live x).mp (left_ne_zero_of_mul h), ?_, ?_, ?_⟩
  · rw [root_eq]
    exact hu
  · intro h d l r dl dh
    have e := mixed_zero h d (by omega) (by omega) (by omega) (by omega)
    rw [root_eq] at e ⊢
    change Weyl.C (circle 14 (by decide)) _ _ _ _ = _
    rw [Full.scaled_C]
    exact mul_eq_zero_of_left e _
  · intro h d l r dl dh
    rw [root_eq]
    change Weyl.C (circle 14 (by decide)) _ _ _ _ = Weyl.C (circle 14 (by decide)) _ _ _ _
    by_cases off : h ≠ 0 ∨ d ≠ 0
    · have e := self_mismatch h d (by omega) (by omega) (by omega) (by omega) off
      rw [root_eq] at e
      rw [Full.scaled_C,Full.scaled_C]
      exact (mul_eq_zero_of_left e.1 _).trans (mul_eq_zero_of_left e.2 _).symm
    simp only [not_or, not_not] at off
    rw [off.1, off.2]
    exact hu.trans hv.symm

/-- The factor 7 converts a 210-level physical period into seven
30-level blocks for the cyclic Weyl register. The support masks here
are exactly the classes of 3 and 7. -/
def Code (L : ℕ) (hL : 0 < L) (U V : ℤ → ℂ) : Prop :=
  let γ := circle (7*L) (by omega)
  SupportPrice.Periodic (7*L) U ∧ SupportPrice.Periodic (7*L) V ∧
  (∀ x, U x ≠ 0 ↔ P x) ∧ (∀ x, V x ≠ 0 ↔ Q x) ∧
  Weyl.C γ U U 0 0 = 1 ∧ Weyl.C γ V V 0 0 = 1 ∧
  Weyl.Recovery (Weyl.family γ 1 1 U V)

theorem code_iff {L : ℕ} (hL : 0 < L) (U V : ℤ → ℂ) :
    Code L hL U V ↔
      Valid P Q 1 1 (210*L) U V ∧ (∀ x, P x → U x ≠ 0) ∧ (∀ x, Q x → V x ≠ 0) := by
  let γ := circle (7*L) (by omega)
  have e : root (30*(7*L)) = γ.χ 1 := by
    change root _ = chi (7*L) 1
    unfold root chi
    push_cast
    rw [mul_one]
  rw [show 210*L = 30*(7*L) by omega]
  constructor
  · rintro ⟨pu,pv,mu,mv,nu,_,recov⟩
    have hc := (Weyl.recovery_iff γ (fun _ => rfl) U V pu pv).mp recov
    refine ⟨⟨pu,pv,fun x => (mu x).mp,fun x => (mv x).mp,?_,?_,?_⟩,
      fun x => (mu x).mpr,fun x => (mv x).mpr⟩
    · rw [e]; exact nu
    · intro h d l r dl dh
      rw [e]
      exact (hc h d ⟨l,r,dl,dh⟩).1
    · intro h d l r dl dh
      rw [e]
      exact (hc h d ⟨l,r,dl,dh⟩).2
  · rintro ⟨t,mu,mv⟩
    have nu := t.norm
    have nv := (t.matchDiag 0 0 (by decide) (by decide) (by decide) (by decide)).symm.trans nu
    rw [e] at nu nv
    refine ⟨t.perU,t.perV,fun x => ⟨t.left x,mu x⟩,fun x => ⟨t.right x,mv x⟩,nu,nv,
      (Weyl.recovery_iff γ (fun _ => rfl) U V t.perU t.perV).mpr ?_⟩
    rintro h d ⟨l,r,dl,dh⟩
    have m := t.mixed h d l r dl dh
    have f := t.matchDiag h d l r dl dh
    rw [e] at m f
    exact ⟨m,f⟩

/-- The unrestricted-amplitude column of Theorem 3 at q = 7. -/
theorem minimum : IsLeast {L : ℕ | ∃ hL U V, Code L hL U V} 2 := by
  constructor
  · obtain ⟨U,V,t⟩ := construction
    exact ⟨by decide,U,V,(code_iff _ _ _).mpr t⟩
  · rintro L ⟨hL,U,V,h⟩
    by_contra low
    have e : L = 1 := by omega
    subst L
    obtain ⟨t,u,v⟩ := (code_iff hL U V).mp h
    exact one_impossible t (u 75 (by unfold P; decide)) (v 77 (by unfold Q; decide))

theorem ratio_obstruction {U V : ℤ → ℂ} (h : Code 2 (by decide) U V) :
    (↑(Real.sqrt 5):ℂ) ∈ ratioField U V := by
  obtain ⟨t,u,v⟩ := (code_iff _ U V).mp h
  exact sqrt_five t (u 75 (by unfold P; decide)) (v 77 (by unfold Q; decide))

end QS.Seven
