import CharTwo.CupCanonical
import CharTwo.Untwist
import CharTwo.VertexFree

/-!
# Internal grading on cup cohomology and its inverse twist

We use the length projections of the normalized bar complex. Changing
the scalar action leaves the additive projections unchanged.
-/

noncomputable section
namespace CharTwo

set_option autoImplicit false

namespace Vertex.Regular.Grading

variable {K R : Type} [Field K] [CharP K 2] [CommRing R] [Algebra K R]
    {H : ℤ → R → Prop}

def untwist (L : Grading (algebraMap K R) H) :
    Grading (algebraMap K (Untwist K R)) (fun q x => H q (Untwist.val x)) where
  proj := L.proj
  homogeneous := L.homogeneous
  on_pure := L.on_pure
  decompose := L.decompose
  multiply := L.multiply
  scalar c := L.scalar (c^2)
  positive := L.positive

end Vertex.Regular.Grading

namespace AffineGroup

open Vertex
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] (G : AffineGroup K A)

def cupProjection (j : ℤ) : G.H →+ G.H :=
  if 0 ≤ j then (Bar.component K G.Aug j.toNat).toAddMonoidHom else 0

theorem cupProjection_nat (n : ℕ) (x : G.H) :
    G.cupProjection n x = Bar.component K G.Aug n x := by
  rw [cupProjection,ite_eq_left (by omega),Int.toNat_natCast]
  rfl

theorem cupProjection_mem (j : ℤ) (x : G.H) : G.cupProjection j x ∈ G.cupDegree j := by
  rw [cupProjection,cupDegree]
  split
  · exact Bar.component_mem _ _ _ _
  exact Submodule.zero_mem _

theorem cupProjection_pure {q : ℤ} {x : G.H} (hx : x ∈ G.cupDegree q) (p : ℤ) :
    G.cupProjection p x = if p=q then x else 0 := by
  rcases lt_or_ge q 0 with hq | hq
  · rw [G.cupDegree_neg hq,Submodule.mem_bot] at hx
    rw [hx,map_zero,ite_self]
  rw [cupDegree,ite_eq_left hq] at hx
  rw [cupProjection]
  by_cases hp : 0 ≤ p
  · rw [ite_eq_left hp]
    split
    · next h => subst p;exact Bar.component_same hx
    exact Bar.component_other hx (by omega)
  rw [ite_eq_right hp,ite_eq_right (by omega)]
  rfl

theorem cupProjection_total (x : G.H) : ∃ T : Finset ℤ, ∑ j ∈ T, G.cupProjection j x = x := by
  obtain ⟨N,hN⟩ := Bar.sum_components x
  refine ⟨(Finset.range N).image (fun i : ℕ => (i : ℤ)),?_⟩
  rw [Finset.sum_image (by intro i _ j _ h;exact Int.ofNat_inj.mp h)]
  simpa only [G.cupProjection_nat] using hN

variable [Algebra.FiniteType K A]

def internalGrading : Regular.Grading (algebraMap K G.H) (fun q x => x ∈ G.cupDegree q) where
  proj := G.cupProjection
  homogeneous := G.cupProjection_mem
  on_pure := G.cupProjection_pure
  decompose := G.cupProjection_total
  multiply := G.cupDegree_mul
  scalar c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ G.cupGrading.one
  positive := by
    intro q x hq hx
    rwa [G.cupDegree_neg hq,Submodule.mem_bot] at hx

abbrev untwistPart (q : ℤ) (x : Untwist K G.H) := x ∈ Untwist.sub (G.cupDegree q)

def untwistGrading : Regular.Grading (algebraMap K (Untwist K G.H)) G.untwistPart :=
  G.internalGrading.untwist

end AffineGroup
end CharTwo
