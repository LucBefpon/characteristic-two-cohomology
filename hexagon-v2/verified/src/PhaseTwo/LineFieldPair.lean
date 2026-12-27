import PhaseTwo.ConeScaleLine
import PhaseTwo.RepIntegration

/-! # The canonical line as an identity on the polynomial algebra -/
namespace PhaseTwo.LineField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
open SquarePair
variable (red : G.Reductive) (x : Null G)
variable (φ : (additiveLine K).Hom G)

omit [Algebra.FiniteType K A] in
theorem path_involutive : (⟨φ.pull⟩ : G.Point K[X]) ^ 2 = 1 := by
  have he : linePoint K (X : K[X]) = (additiveLine K).generic :=
    linePoint_eval (additiveLine K).generic
  change (φ.point (additiveLine K).generic)^2 = 1
  rw [← he,sq,← map_mul,← linePoint_add,show (X : K[X]) + X = 0 from by
    rw [← two_mul,CharTwo.Extension.TangentAndRees.two_eq_zero_of_algebra (K := K) K[X],zero_mul],linePoint_zero,map_one]

def pathPoint : G.Involutions →ₐ[K] K[X] :=
  G.involutionPoints.symm ⟨⟨φ.pull⟩,path_involutive φ⟩

omit [Algebra.FiniteType K A] in
theorem path_restrict (a : A) :
    pathPoint φ (Inversion.restrict G.σ a) = φ.pull a := rfl

omit [Algebra.FiniteType K A] in
theorem path_injective :
    Function.Injective (pathPoint (G := G)) := by
  intro φ ψ h
  exact Hom.ext (AlgHom.ext fun a => DFunLike.congr_fun h (Inversion.restrict G.σ a))

def Canonical : Prop := Paired red (ray x) (pathPoint φ)

theorem unique {φ ψ : (additiveLine K).Hom G} (h : Canonical red x φ) (k : Canonical red x ψ) :
    φ = ψ :=
  path_injective (Paired.right h k)

theorem canonical_iff :
    Canonical red x φ ↔ ∀ a, ray x (forward red (Inversion.restrict G.σ a)) = (φ.pull a)^2 := by
  unfold Canonical
  rw [paired_iff_forward]
  constructor
  · exact fun h a => h (Inversion.restrict G.σ a)
  intro h b
  obtain ⟨a,rfl⟩ := Inversion.restrict_surjective G.σ b
  exact h a

variable [IsAlgClosed K]

theorem canonical_closed_iff :
    Canonical red x φ ↔ ∀ t : K, φ.point (linePoint K t) = line red x t := by
  constructor
  · intro h t
    have hp := Paired.map h (aeval t)
    rw [ray_ground] at hp
    have e := hp.right (exponential red (scale x t))
    exact Point.ext (AlgHom.ext fun a => DFunLike.congr_fun e (Inversion.restrict G.σ a))
  intro h a
  apply Polynomial.funext
  intro t
  have he : (aeval t).comp (pathPoint φ) =
      involutionEval (expPoint red (scale x t)).val (expPoint red (scale x t)).property := by
    apply AlgHom.ext
    intro b
    obtain ⟨c,rfl⟩ := Inversion.restrict_surjective G.σ b
    exact congrArg (fun p : G.Point K => p.eval c) (h t)
  have e := exponential red (scale x t) a
  change atNull (scale x t) _ = _ at e
  rw [← ray_ground,← he] at e
  exact e

theorem canonical_closed : ∃! φ, Canonical red x φ := by
  obtain ⟨ψ,_,hψ⟩ := Rep.canonical_integrates red x
  have hp := (canonical_closed_iff red x ψ).mpr hψ
  exact ⟨ψ,hp,fun _ h => unique red x h hp⟩

end
end PhaseTwo.LineField
