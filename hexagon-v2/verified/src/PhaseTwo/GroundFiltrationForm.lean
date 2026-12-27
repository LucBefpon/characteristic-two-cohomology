import PhaseTwo.GroundFiltrationCoefficient
import PhaseTwo.GroundCostandard

/-! # Comparison of a representation on the relative twist with its geometric untwist -/

namespace PhaseTwo.GroundFiltration
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 620000
variable {K A M L N : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] [AddCommGroup N] [Module L N]
    {V : G.frobeniusTwist.Representation M} {Z : (G.extendField L).Representation N}
    {F : (G.extendField L).Flag} {d : F.Data}
    {σ : (splitTorus K F.rank).Hom G.frobeniusTwist}


open Representation UpperField AddMonoidAlgebra

/-- On the geometric representation, multiplication by c transports to
multiplication by c² after extension of the ground-field module. -/
structure Form (V : G.frobeniusTwist.Representation M)
    (Z : (G.extendField L).Representation N) where
  e : N ≃+ L ⊗[K] M
  smul : ∀ (c : L) x, e (c • x) = c^2 • e x
  act : ∀ (g : (G.extendField L).Point L) x,
    e (Z.onPoints g x) = V.onTest L (G.frobeniusTwist.restrictPoint L L
      ((G.relativeFrobenius.scalarExtension L).point g)) (e x)

def read (K : Type) [Field K] {r : ℕ} (μ : Lattice r) : SplitMap.Laurent K r →ₗ[K] K :=
  (Finsupp.lapply μ).comp (coeffLinearEquiv K).toLinearMap

open scoped Classical in
theorem read_single (K : Type) [Field K] {r : ℕ} (μ ν : Lattice r) :
    read K μ (single ν (1:K)) = if ν = μ then 1 else 0 := by
  change (Finsupp.single ν (1:K)) μ = _
  rw [Finsupp.single_apply]

def project {r : ℕ} (σ : (splitTorus K r).Hom G.frobeniusTwist)
    (V : G.frobeniusTwist.Representation M) (μ : Lattice r) : M →ₗ[K] M :=
  operator V σ (read K μ)

namespace Form
variable (p : Form V Z) (hs : Matches F σ)
include hs

omit [CharP L 2] [IsAlgClosed L] in
theorem torus (t : TorusPoints L F.rank) (x : N) :
    V.onTest L (σ.point ((splitTorus K F.rank).restrictPoint L L (squared K t))) (p.e x) =
      p.e (Z.onPoints (F.T.τ t) x) := by
  rw [← σ.scalarExtension_point L,hs,p.act]

theorem coefficient (u : M →ₗ[K] K) {x : N} {ν : F.P} (hx : x ∈ d.weight Z ν) :
    (pulled V σ u).baseChange L (p.e x) =
      scalar L u (p.e x) ⊗ₜ[K] single ν (1:K) := by
  let := splitTorus_finiteType K F.rank
  apply ((splitTorus K F.rank).extendField L).separating_of_smooth
    (Smooth.extendField (G := splitTorus K F.rank) L (splitTorus_smooth K F.rank))
  intro g
  obtain ⟨t,rfl⟩ := squared_surjective K g
  have he := (d.weights.mem_eig _).mp hx (F.T.τ t) ⟨t,rfl⟩
  rw [pulled_point,p.torus hs,he,p.smul,map_smul,← Scalar.smul_one,map_smul,squared_eval]
  change (F.T.χ ν (F.T.τ t)) ^ 2 * scalar L u (p.e x) = _
  rw [F.T.χ_apply,mul_comm]
  rfl

end Form

end
end PhaseTwo.GroundFiltration
