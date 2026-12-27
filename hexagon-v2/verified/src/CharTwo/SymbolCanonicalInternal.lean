import CharTwo.SymbolCanonicalComparison
import CharTwo.VertexCanonicalComparison

/-!
# The internal grading and coaction in an equivalent cohomology model

The finite sum decomposition and stability under all slices of the
coaction transfer through the same equivalence as the canonical shift.
-/
namespace CharTwo
noncomputable section
set_option autoImplicit false
open Canonical
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
  [CommRing S] [Algebra K S] {U : IndexedAlgebra K R ℤ} {V : IndexedAlgebra K S ℤ}
  {G : AffineGroup K A} {X : G.AlgebraAction R} {Y : G.AlgebraAction S}

namespace Canonical.GradingEquiv
variable (d : GradingEquiv U V)

def internal (L : Internal U) : Internal V where
  proj i := {
    toFun x := d.e (L.proj i (d.e.symm x))
    map_zero' := by rw [map_zero,map_zero,map_zero]
    map_add' := fun x y => by rw [map_add,map_add,map_add] }
  homogeneous i x := (d.mem i _).mpr (L.homogeneous i (d.e.symm x))
  on_pure := by
    intro q x hx p
    change d.e (L.proj p (d.e.symm x)) = _
    have hy : d.e.symm x ∈ U.space q := (d.symm.mem q x).mpr hx
    rw [L.on_pure hy]
    split
    · exact d.e.apply_symm_apply _
    exact map_zero _
  decompose x := by
    obtain ⟨T,hT⟩ := L.decompose (d.e.symm x)
    refine ⟨T,?_⟩
    change ∑ i ∈ T, d.e (L.proj i (d.e.symm x)) = x
    rw [←map_sum,hT,d.e.apply_symm_apply]
  multiply := V.mul
  scalar c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ V.one
  positive := by
    intro q x hq hx
    have hy : d.e.symm x ∈ U.space q := (d.symm.mem q x).mpr hx
    exact d.e.symm.injective ((L.positive hq hy).trans (map_zero d.e.symm).symm)

theorem projection (L : Internal U) (i : ℤ) (x : R) :
    (d.internal L).proj i (d.e x) = d.e (L.proj i x) := by
  change d.e (L.proj i (d.e.symm (d.e x))) = _
  rw [d.e.symm_apply_apply]

theorem graded (hx : Graded U X) (h : X.Equivariant Y d.e.toAlgHom) :
    Graded V Y := by
  intro g i y hy
  obtain ⟨x,rfl⟩ := d.e.surjective y
  have he : Y.act g (d.e x) = d.e (X.act g x) := h.on_act g x
  rw [he,d.mem]
  exact hx g i x ((d.mem i _).mp hy)

include d in
theorem part_finite (hf : ∀ i, Module.Finite K (U.space i)) (i : ℤ) :
    Module.Finite K (V.space i) := by
  let := hf i
  exact Module.Finite.equiv (d.pieceEquiv i)

theorem part_stable (h : X.Equivariant Y d.e.toAlgHom)
    (hs : ∀ i (u : G.Dual) (a : U.space i), X.rep.action u a.val ∈ U.space i)
    (i : ℤ) (u : G.Dual) (b : V.space i) : Y.rep.action u b.val ∈ V.space i := by
  obtain ⟨a,rfl⟩ := (d.pieceEquiv i).surjective b
  have he : Y.rep.action u (d.e a.val) = d.e (X.rep.action u a.val) := h.on_rep u a.val
  rw [pieceEquiv_val, he, d.mem]
  exact hs i u a

end Canonical.GradingEquiv

namespace AffineGroup
variable [CharP K 2] [Algebra.FiniteType K A] (G)

/-- Derived endomorphisms really are the direct sum of their nonnegative
homogeneous pieces. -/
def extInternal : Internal G.extGrading :=
  G.extCanonicalEquiv.internal G.cupInternal

theorem ext_projection (i : ℤ) (x : G.H) :
    G.extInternal.proj i (G.barExt x) = G.barExt (G.cupProjection i x) :=
  G.extCanonicalEquiv.projection G.cupInternal i x

theorem ext_part_finite (j : ℤ) : Module.Finite K (G.extGrading.space j) :=
  G.extCanonicalEquiv.part_finite G.cup_part_finite j

theorem ext_part_stable (s : G.Smooth) (j : ℤ) (u : G.Dual)
    (a : G.extGrading.space j) : G.extAction.rep.action u a.val ∈ G.extGrading.space j :=
  G.extCanonicalEquiv.part_stable G.bar_to_ext (G.cup_part_stable s) j u a

end AffineGroup
end
end CharTwo
