import PhaseTwo.RegularLiftPrimitive

/-!
# Killing the central defect simultaneously in every coordinate
-/
namespace PhaseTwo.RegularLift
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {E A Ω : Type} [Field E] [CommRing A] [Algebra E A]
    {R S : Type} [CommRing R] [CommRing S]
    {v : Ω → A →ₐ[E] E} {i : E →+* R} {j : E →+* S}

variable {L B C : Type} [Field L] [CommRing B] [Algebra L B] [CommRing C] [Algebra L C]
    [Algebra L R] [Algebra L S] {Y : AffineGroup L B} {G : AffineGroup L C}
    {X : AffineGroup E A}

variable {p : R →ₐ[L] S} {π : Y.Hom G}

theorem Splits.operator (h : Splits X) (i : E →+* R) (p : R →ₐ[L] S) :
    ∃ T : (X.Point E × X.Point E → R) →ₗ[L] (X.Point E → R),
      (∀ c, T c ∈ smallValues (points X) i p) ∧
      ∀ c ∈ smallValues (pairs X) i p, Cocycle c → coboundary L (T c) = c := by
  let W := smallValues (points X) i p
  let d := (coboundary L).comp W.subtype
  obtain ⟨r,hr⟩ := d.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr d.surjective_rangeRestrict)
  obtain ⟨P,hP,hfix⟩ := projection d.range
  let t := P.codRestrict d.range hP
  refine ⟨W.subtype.comp (r.comp t),fun c => (r (t c)).property,fun c hc he => ?_⟩
  obtain ⟨a,ha,hd⟩ := h.primitive hc he
  have hm : c ∈ d.range := ⟨⟨a,ha⟩,hd⟩
  have ht : d (r (t c)) = P c := congrArg Subtype.val (LinearMap.congr_fun hr (t c))
  exact ht.trans (hfix c hm)

variable {f : X.Point E → Y.Point R}

theorem Splits.correct (h : Splits X) (hq : RingHom.ker p ^ 2 = ⊥)
    (hπ : CentralIsogeny π) (hf : Family (points X) i f)
    (h₁ : ∀ s, Point.extend p (defect f s) = 1) (h₂ : ∀ s, π.point (defect f s) = 1) :
    ∃ a : X.Point E → Y.Point R, Family (points X) i a ∧
      (∀ s, Point.extend p (a s) = 1) ∧ (∀ s, π.point (a s) = 1) ∧
      ∀ x y, a x * a y = defect f (x,y) * a (x*y) := by
  obtain ⟨T,hT,hc⟩ := h.operator i p
  obtain ⟨a,ha,he⟩ := operate hq h₁ T (fun b => (hT (differences (defect f) b)).2)
  refine ⟨a,regular_iff.mpr (fun b => ?_),ha,fun s => ?_,fun x y => ?_⟩
  · rw [he]; exact (hT _).1
  · apply deviation_ext
    intro c
    have hz : differences (defect f) (π.pull c) = 0 := by
      funext t
      rw [differences,← project_deviation,h₂,deviation_one,Pi.zero_apply]
    have ht := he (π.pull c)
    rw [hz,map_zero] at ht
    rw [project_deviation,deviation_one]
    exact congrFun ht s
  apply deviation_ext
  intro b
  have hv : differences (defect f) b ∈ smallValues (pairs X) i p :=
    ⟨regular_iff.mp hf.defect_regular b,fun s => deviation_mem (h₁ s) b⟩
  have hr := hc _ hv (defect_cocycle hq h₁ (fun s => hπ.central R _ (h₂ s)) b)
  rw [← he] at hr
  have ht := congrFun hr (x,y)
  rw [coboundary_apply] at ht
  rw [deviation_mul hq (ha x) (ha y),deviation_mul hq (h₁ _) (ha _)]
  exact sub_eq_iff_eq_add.mp ht

end
end PhaseTwo.RegularLift
