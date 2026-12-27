import CharTwo.VertexMatrixConeInvariants

/-!
# Companion test for the reduced involutions

The universal involution is a matrix in the group equal to its own
inverse. On all reduced algebras this is precisely the condition of
satisfying the defining equations of G on the pair (P,P). Conjugation
and invariance still use arbitrary algebras.
-/
namespace CharTwo.AffineGroup.Representation
noncomputable section
set_option autoImplicit false

variable {K A M S ι : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} (V : G.Representation M) (b : Module.Basis ι K M)
    [Fintype ι] [DecidableEq ι]

def matrixI : Matrix ι ι G.Involutions :=
  V.pointMatrix b G.Involutions G.universalI

theorem matrixI_square : V.matrixI b ^ 2 = 1 := by
  rw [matrixI,←map_pow,G.universalI_sq,map_one]

theorem matrixI_map (p : G.Involutions →ₐ[K] S) :
    (V.matrixI b).map p = V.pointMatrix b S (Point.extend p G.universalI) := rfl

theorem matrixI_conjugate [CharP K 2] [Algebra.FiniteType K A] (s : G.Smooth)
    (p : G.Involutions →ₐ[K] S) (g : G.Point S) :
    (V.matrixI b).map ((G.involutionAction s).point p g) =
      (V.pointGL b S g).inv * (V.matrixI b).map p * (V.pointGL b S g).val := by
  have e : Point.extend ((G.involutionAction s).point p g) G.universalI =
      g⁻¹ * Point.extend p G.universalI * g := Point.ext (G.involution_point s p g)
  rw [matrixI_map,matrixI_map,e,map_mul,map_mul]
  rfl

theorem FaithfulOnTests.matrixI_separates {V : G.Representation M} (h : V.FaithfulOnTests) :
    Function.Injective (fun p : G.Involutions →ₐ[K] S => (V.matrixI b).map p) := by
  intro p q e
  have he : Point.extend p G.universalI = Point.extend q G.universalI := h.point_injective b e
  apply AlgHom.ext
  intro x
  obtain ⟨a,rfl⟩ := Inversion.restrict_surjective G.σ x
  exact congrArg (fun g : G.Point S => g.eval a) he

namespace ClosedInGL
variable {V b} (h : V.ClosedInGL b)
include h

theorem involution_equations (m : Matrix ι ι S) :
    RingHom.ker (V.glCoordinates b).toRingHom ≤ RingHom.ker (evalGL (K := K) m m).toRingHom ↔
      ∃ g : G.Point S, V.pointMatrix b S g = m ∧ g^2 = 1 := by
  rw [←h.equations]
  constructor
  · rintro ⟨g,rfl,he⟩
    have hi := h.point_injective he
    exact ⟨g,rfl,by rw [sq]; exact (congrArg (· * g) hi.symm).trans (inv_mul_cancel _)⟩
  rintro ⟨g,rfl,hg⟩
  rw [sq] at hg
  exact ⟨g,rfl,congrArg (V.pointMatrix b S) (inv_eq_of_mul_eq_one_right hg)⟩

theorem involution_image [IsReduced S] (m : Matrix ι ι S) :
    (∃ p : G.Involutions →ₐ[K] S, (V.matrixI b).map p = m) ↔
      RingHom.ker (V.glCoordinates b).toRingHom ≤ RingHom.ker (evalGL (K := K) m m).toRingHom := by
  rw [h.involution_equations]
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨_,rfl,(G.involutionPoints p).property⟩
  rintro ⟨g,rfl,hg⟩
  exact ⟨(G.involutionPoints (R := S)).symm ⟨g,hg⟩,rfl⟩

variable [CharP K 2] [Algebra.FiniteType K A] (s : G.Smooth)

theorem involution_conjugation :
    V.ByConjugation b (V.matrixI b) (G.involutionAction s) :=
  ⟨fun _ _ _ => h.faithful.matrixI_separates b,fun _ _ _ p g => V.matrixI_conjugate b s p g⟩

theorem involution_invariants :
    V.matrixInvariants b (V.matrixI b) = (G.involutionAction s).firstInvariants :=
  h.invariants_eq (h.involution_conjugation s)

end ClosedInGL
end
end CharTwo.AffineGroup.Representation
