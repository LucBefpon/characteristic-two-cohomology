import PhaseTwo.ManuscriptOrbitDoubleAll
import PhaseTwo.RepCFaceSplit

/-!
# Strictness for the order cutoff on a height quotient
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Double

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Vertex CharTwo.Vertex.FRegular CharTwo.FamilyFields
open CharTwo.Extension.TangentAndRees CharTwo.Extension.ConstantRees
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Clauses
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 180000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S]

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {J : Finset F.P} {red : G.Reductive} {x : Null G}

open _root_.PhaseTwo.Rep
open CharTwo.Extension.TangentAndRees.HeightFiltration


variable {U : Submodule K R} {g : NatGrading K R} {h : NatGrading K S}

def part (g : NatGrading K R) (hp : ∀ n (x : U), g.proj n x.val ∈ U)
    (n : ℕ) (x : U) : U := ⟨_,hp n x⟩

omit [CharP K 2] [IsAlgClosed K] in
theorem projected (f : U →ₗ[K] S) (hp : ∀ n (x : U), g.proj n x.val ∈ U)
    (hf : ∀ n (x : U), x.val ∈ g.degSpace n → f x ∈ h.degSpace n) (n : ℕ) (x : U) :
    h.proj n (f x) = f (part g hp n x) := by
  obtain ⟨s,hs⟩ := g.decompose x.val
  have hx : ∑ i ∈ s, part g hp i x = x := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact hs
  conv_lhs => rw [←hx,map_sum,map_sum]
  have he (i : ℕ) :
      h.proj n (f (part g hp i x)) = if n = i then f (part g hp i x) else 0 := by
    obtain ⟨y,hy⟩ := hf i (part g hp i x) (g.proj_mem_degSpace i x.val)
    rw [←hy,h.proj_idem]
  simp only [he,Finset.sum_ite_eq]
  split
  · rfl
  next hn =>
    rw [show part g hp n x = 0 from Subtype.ext (g.proj_eq_zero_of_notMem hs hn),map_zero]

omit [CharP K 2] [IsAlgClosed K] in
theorem filtered_lift (f : U →ₗ[K] S) (hp : ∀ n (x : U), g.proj n x.val ∈ U)
    (hf : ∀ n (x : U), x.val ∈ g.degSpace n → f x ∈ h.degSpace n) (q : ℕ) (z : S) :
    (∃ x : U, x.val ∈ g.tail q ∧ f x = z) ↔
      z ∈ LinearMap.range f ∧ z ∈ h.tail q := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨⟨x,rfl⟩,fun n hn => ?_⟩
    rw [projected f hp hf,show part g hp n x = 0 from Subtype.ext (hx n hn),map_zero]
  rintro ⟨⟨x,rfl⟩,hz⟩
  refine ⟨x - ∑ i ∈ Finset.range q, part g hp i x,fun n hn => ?_,?_⟩
  · rw [Submodule.coe_sub,Submodule.coe_sum,map_sub,map_sum]
    simp only [part,g.proj_idem,Finset.sum_ite_eq,Finset.mem_range,ite_eq_left hn,sub_self]
  rw [map_sub,map_sum,Finset.sum_eq_zero,sub_zero]
  exact fun i hi => (projected f hp hf i x).symm.trans (hz i (Finset.mem_range.mp hi))

end PhaseTwo.ManuscriptOrbit.Double
