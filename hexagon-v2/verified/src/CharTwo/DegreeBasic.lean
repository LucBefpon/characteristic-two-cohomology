import CharTwo.BarJacobsonConstants
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Field degrees attached to maps of domains

We use the canonical inclusion of actual fraction fields. A positive
value of the natural-number degree implies module finiteness. Keeping
the map explicit makes the tower law applicable to Frobenius embeddings,
even when the three rings have the same underlying type.
-/
namespace CharTwo.Degree
noncomputable section
open Jacobson
set_option autoImplicit false

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

def rank (f : R →+* S) : ℕ :=
  letI := f.toAlgebra
  Module.finrank R S

theorem rank_one {E F : Type*} [Field E] [Field F] (f : E →+* F) :
    rank f = 1 ↔ Function.Bijective f := by
  let := f.toAlgebra
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap

theorem rank_comp {E F L : Type*} [Field E] [Field F] [Field L] (f : E →+* F) (g : F →+* L) :
    rank f * rank g = rank (g.comp f) := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  let : IsScalarTower E F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Module.finrank_mul_finrank E F L

theorem rank_positive {E F : Type*} [Field E] [Field F] (f : E →+* F) :
    0 < rank f ↔ f.Finite := by
  let := f.toAlgebra
  exact ⟨fun h => Module.finite_of_finrank_pos (R := E) (M := F) h,
    fun h => by
      let : Module.Finite E F := h
      exact Module.finrank_pos⟩

variable [IsDomain R] [IsDomain S] [IsDomain T] (f : R →+* S) (hf : Function.Injective f)

/-- The extension sending a fraction a/b to f(a)/f(b). -/
abbrev fieldMap : FractionRing R →+* FractionRing S := incl (FractionRing S) f hf

def degree : ℕ := rank (fieldMap f hf)

theorem fieldMap_apply (x : R) : fieldMap f hf (algebraMap R (FractionRing R) x) =
    algebraMap S (FractionRing S) (f x) := incl_apply _ f hf x

theorem degree_positive : 0 < degree f hf ↔ (fieldMap f hf).Finite :=
  rank_positive _

theorem degree_one : degree f hf = 1 ↔ Function.Bijective (fieldMap f hf) :=
  rank_one _

omit [IsDomain R] [IsDomain S] in
theorem rank_fraction {E F : Type*} [Field E] [Field F] [Algebra R E] [IsFractionRing R E]
    [Algebra S F] [IsFractionRing S F] (i : E →+* F)
    (h : ∀ x, i (algebraMap R E x) = algebraMap S F (f x)) : rank i = rank f := by
  let := f.toAlgebra
  let := i.toAlgebra
  let := ((algebraMap S F).comp f).toAlgebra
  let : IsScalarTower R S F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower R E F := IsScalarTower.of_algebraMap_eq fun x => (h x).symm
  exact IsFractionRing.finrank_eq R E S F

theorem degree_eq_rank : degree f hf = rank f :=
  rank_fraction f _ (fieldMap_apply f hf)

theorem degree_pos (h : f.Finite) : 0 < degree f hf := by
  let := f.toAlgebra
  let : Module.Finite R S := h
  let : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  rw [degree_eq_rank]
  exact Module.finrank_pos

theorem degree_bijective (h : Function.Surjective f) : degree f hf = 1 := by
  apply (degree_one f hf).mpr
  refine ⟨(fieldMap f hf).injective,fun z => ?_⟩
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective S z
  obtain ⟨x,rfl⟩ := h a
  obtain ⟨y,rfl⟩ := h b
  exact ⟨algebraMap R (FractionRing R) x / algebraMap R (FractionRing R) y,
    by rw [map_div₀,fieldMap_apply,fieldMap_apply]⟩

variable (g : S →+* T) (hg : Function.Injective g)

theorem fieldMap_comp : (fieldMap g hg).comp (fieldMap f hf) = fieldMap (g.comp f) (hg.comp hf) := by
  apply IsFractionRing.ringHom_ext (A := R)
  intro x
  rw [RingHom.comp_apply,fieldMap_apply,fieldMap_apply,fieldMap_apply,RingHom.comp_apply]

theorem degree_comp : degree f hf * degree g hg = degree (g.comp f) (hg.comp hf) := by
  unfold degree
  rw [rank_comp,fieldMap_comp]

theorem degree_congr {j : R →+* S} (hj : Function.Injective j) (h : ∀ x, f x = j x) :
    degree f hf = degree j hj := by
  obtain rfl := RingHom.ext h
  rfl

end
end CharTwo.Degree
