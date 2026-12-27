import PhaseTwo.MultiplicityLocalGraded
import PhaseTwo.OrbitGraded

/-!
# A homogeneous quotient of a tangent ring is its own tangent cone

This identifies the scheme tangent ring of the paired Lie closure
at its actual vertex with the coordinate ring of that closure.
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B]

open CharTwo.Extension.TangentAndRees
variable {m : Ideal R} {f : Tangent m →ₐ[K] B}

def tangentGrading (K : Type) [Field K] [Algebra K R] (m : Ideal R) :
    NatGrading K (Tangent m) where
  proj := projectionLinear K (adic m)
  proj_idem q i x := project_of_piece (project_piece (K := K) i x) q
  decompose x := by
    obtain ⟨p,rfl⟩ := grMk_surjective (adic m) x
    refine ⟨p.val.support,?_⟩
    change ∑ i ∈ p.val.support, proj (adic m) i (grMk (adic m) p) = _
    simp only [proj_grMk,sum_term]
  proj_one q := project_of_piece (K := K)
    (mem_piece.mpr ⟨1,Symbol.mem_zero _ _,term_one _ _⟩) q
  proj_mul r p q x y := project_of_piece (mul_piece (project_piece (K := K) p x)
    (project_piece q y)) r

def vertexGrading (hf : Function.Surjective f) (hg : Graded (RingHom.ker f)) :
    NatGrading K B :=
  ((tangentGrading K m).quotient (RingHom.ker f) hg).transport
    (Ideal.quotientKerAlgEquivOfSurjective hf)

theorem vertex_projection (hf : Function.Surjective f) (hg : Graded (RingHom.ker f))
    (q : ℕ) (x : Tangent m) :
    (vertexGrading hf hg).proj q (f x) = f (proj (adic m) q x) := by
  let e := Ideal.quotientKerAlgEquivOfSurjective hf
  have he : e (Ideal.Quotient.mk _ x) = f x :=
    Ideal.quotientKerAlgEquivOfSurjective_mk hf _
  let g := (tangentGrading K m).quotient (RingHom.ker f) hg
  change e (g.proj q (e.symm (f x))) = _
  rw [← he,e.symm_apply_apply]
  exact Ideal.quotientKerAlgEquivOfSurjective_mk hf _

theorem vertex_filtration (hf : Function.Surjective f) (hg : Graded (RingHom.ker f)) :
    adic (vertex f) = (vertexGrading hf hg).selfFilt := by
  funext q
  ext b
  change b ∈ vertex f ^ q ↔ b ∈ (vertexGrading hf hg).tail q
  rw [vertex_power hf,NatGrading.mem_tail_iff]
  constructor
  · rintro ⟨x,hx,rfl⟩ i hi
    rw [vertex_projection hf hg,hx i hi,map_zero]
  intro hb
  induction q with
  | zero =>
    obtain ⟨x,rfl⟩ := hf b
    exact ⟨x,fun _ hi => (Nat.not_lt_zero _ hi).elim,rfl⟩
  | succ q ih =>
    obtain ⟨x,hx,rfl⟩ := ih fun i hi => hb i (by omega)
    refine ⟨_,remainder K hx,?_⟩
    rw [map_sub,← vertex_projection hf hg,hb q q.lt_succ_self,sub_zero]

def vertexTangent (hf : Function.Surjective f) (hg : Graded (RingHom.ker f)) :
    Tangent (vertex f) ≃ₐ[K] B :=
  (PhaseTwo.Orbit.changeGr K (vertex_filtration hf hg)).trans
    ((vertexGrading hf hg).grEquiv AlgEquiv.refl)

def reducedVertexTangent [IsReduced B] (hf : Function.Surjective f) (hg : Graded (RingHom.ker f)) :
    Reduced (Tangent (vertex f)) ≃ₐ[K] B :=
  (reductionCongr (vertexTangent hf hg)).trans
    ((Ideal.quotientEquivAlgOfEq K (nilradical_eq_zero B)).trans (AlgEquiv.quotientBot K B))

end
end PhaseTwo.Multiplicity
