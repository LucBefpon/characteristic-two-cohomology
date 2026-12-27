import CharTwo.SymbolCorrection

/-!
# The grading on cohomology of the order-one differential

The images of homogeneous cycles generate additively. Homogeneous projections
on cochains preserve cycles and send boundaries to boundaries, so they also
split these images on cohomology.
-/

namespace CharTwo.Symbol
open Frontier.Tate
set_option autoImplicit false
noncomputable section

variable {A : Type} [CommRing A]
variable (K : Type) [Field K] [Algebra K A]

/-- The k-subspace of terms of degree `q`. -/
def grade (W : ℕ → Ideal A) [Filtration W] (q : ℕ) : Submodule K (Gr W) where
  __ := homogeneous W q
  smul_mem' := by
    intro c x hx
    obtain ⟨a, ha, rfl⟩ := (mem_homogeneous W).mp hx
    rw [Algebra.smul_def, gr_algebraMap, term_mul]
    apply (mem_homogeneous W).mpr
    have reindex : ∀ j, ∀ (b : A) (hb : b ∈ W j), j = q → ∃ a ha, term W q a ha =
        term W j b hb := by
      intro j b hb hj
      subst j
      exact ⟨b, hb, rfl⟩
    exact reindex _ _ _ (Nat.zero_add q)

theorem mem_grade (W : ℕ → Ideal A) [Filtration W] {q : ℕ} {x : Gr W} :
    x ∈ grade K W q ↔ ∃ a ha, term W q a ha = x := mem_homogeneous W

namespace Tangent
variable [CharP A 2] {s : A →+* A} {m : Ideal A} [Fixes K s] (h : Tangent s m)

/-- The cohomological degree-q piece. -/
def piece (q : ℕ) : Submodule K (h.differential K).H :=
  (h.differential K).piece (grade K (adic m) q)

theorem mem_piece {q : ℕ} {x : (h.differential K).H} :
    x ∈ h.piece K q ↔ ∃ z : (h.differential K).cycles,
      z.val ∈ grade K (adic m) q ∧ (h.differential K).cls z = x := Iff.rfl

theorem symbol_mem {q : ℕ} (a : fixedRing s) (ha : a.val ∈ m ^ q) :
    h.symbol K a ha ∈ h.piece K q :=
  ⟨h.cycle K a ha, (mem_grade K (adic m)).mpr ⟨_, ha, rfl⟩, rfl⟩

/-- Project a cocycle to any one of its homogeneous degrees. -/
def cycleProj (q : ℕ) : (h.differential K).cycles →+ (h.differential K).cycles where
  toFun z := ⟨proj (adic m) q z.val, by
    change h.delta (proj (adic m) q z.val) = 0
    have hz : h.delta z.val = 0 := z.property
    rw [← h.proj_succ_delta, hz, map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ _ _)

theorem cycleProj_kill (q : ℕ) (z : (h.differential K).cycles)
    (hz : (h.differential K).cls z = 0) :
    (h.differential K).cls (h.cycleProj K q z) = 0 := by
  obtain ⟨x, hx⟩ := (h.differential K).cls_eq_zero_iff.mp hz
  apply (h.differential K).cls_eq_zero_iff.mpr
  change ∃ y, h.delta y = proj (adic m) q z.val
  change h.delta x = z.val at hx
  rw [← hx]
  cases q with
  | zero => exact ⟨0, by rw [map_zero, h.proj_zero_delta]⟩
  | succ n => exact ⟨_, (h.proj_succ_delta n x).symm⟩

/-- Projection of cohomology onto a specified internal degree. -/
def classProj (q : ℕ) : (h.differential K).H →+ (h.differential K).H :=
  AddMonoidHom.liftOfSurjective (h.differential K).cls.toAddMonoidHom
    (h.differential K).cls_surjective
    ⟨(h.differential K).cls.toAddMonoidHom.comp (h.cycleProj K q),
      fun z hz => h.cycleProj_kill K q z hz⟩

theorem classProj_cls (q : ℕ) (z : (h.differential K).cycles) :
    h.classProj K q ((h.differential K).cls z) =
      (h.differential K).cls (h.cycleProj K q z) := by
  let D := h.differential K
  let e := AddMonoidHom.liftOfSurjective (G₃ := D.H) D.cls.toAddMonoidHom D.cls_surjective
  let g : {g : D.cycles →+ D.H // D.cls.toAddMonoidHom.ker ≤ g.ker} :=
    ⟨D.cls.toAddMonoidHom.comp (h.cycleProj K q), fun x hx => h.cycleProj_kill K q x hx⟩
  exact DFunLike.congr_fun (congrArg Subtype.val (e.symm_apply_apply g)) z

theorem classProj_piece (q : ℕ) {n : ℕ} {x : (h.differential K).H}
    (hx : x ∈ h.piece K n) :
    h.classProj K q x = if q = n then x else 0 := by
  obtain ⟨z, hz, rfl⟩ := (h.mem_piece K).mp hx
  obtain ⟨a, ha, he⟩ := (mem_grade K _).mp hz
  rw [h.classProj_cls K q z]
  have hp : (h.cycleProj K q z).val = if q = n then z.val else 0 := by
    change proj (adic m) q z.val = _
    rw [← he, proj_term]
  by_cases hq : q = n
  · rw [ite_eq_left hq] at hp ⊢
    rw [show h.cycleProj K q z = z from Subtype.ext hp]
  · rw [ite_eq_right hq] at hp ⊢
    rw [show h.cycleProj K q z = 0 from Subtype.ext hp, map_zero]

theorem classProj_mem (q : ℕ) (x : (h.differential K).H) :
    h.classProj K q x ∈ h.piece K q := by
  obtain ⟨z, rfl⟩ := (h.differential K).cls_surjective x
  rw [h.classProj_cls K q z]
  exact ⟨_, show (h.cycleProj K q z).val ∈ homogeneous (adic m) q from ⟨z.val, rfl⟩, rfl⟩

theorem sum_cycleProj (z : (h.differential K).cycles)
    (p : rees (adic m)) (hp : grMk (adic m) p = z.val) :
    ∑ q ∈ p.val.support, h.cycleProj K q z = z := by
  apply Subtype.ext
  change (h.differential K).cycles.val _ = z.val
  rw [map_sum]
  change (∑ q ∈ p.val.support, proj (adic m) q z.val) = z.val
  rw [← hp]
  simp only [proj_grMk]
  exact sum_term (adic m) p

theorem sum_classProj (x : (h.differential K).H) :
    ∃ S : Finset ℕ, ∑ q ∈ S, h.classProj K q x = x := by
  obtain ⟨z, rfl⟩ := (h.differential K).cls_surjective x
  obtain ⟨p, hp⟩ := grMk_surjective (adic m) z.val
  refine ⟨p.val.support, ?_⟩
  simp only [classProj_cls, ← map_sum, h.sum_cycleProj K z p hp]

/-- No semisimplicity assumption enters finite decomposition by cohomological degree. -/
@[elab_as_elim] theorem piece_induction {P : (h.differential K).H → Prop}
    (x : (h.differential K).H) (zero : P 0) (add : ∀ a b, P a → P b → P (a + b))
    (hom : ∀ q y, y ∈ h.piece K q → P y) : P x := by
  obtain ⟨S, hS⟩ := h.sum_classProj K x
  rw [← hS]
  exact Finset.sum_induction _ P add zero (fun q _ => hom q _ (h.classProj_mem K q x))

end Tangent
end
end CharTwo.Symbol
