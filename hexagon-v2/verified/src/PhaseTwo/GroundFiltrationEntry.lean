import PhaseTwo.GroundFiltrationProjection
import PhaseTwo.HeightKernelCut

/-! # Rational contragredient matrix maps for every maximal-height label -/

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


open Representation UpperField GroundSection CharTwo.Symbol

def entry {r : ℕ} (σ : (splitTorus K r).Hom G.frobeniusTwist)
    (V : G.frobeniusTwist.Representation M) (μ : Lattice r) (u : M →ₗ[K] K) :
    M →ₗ[K] Relative.Twist K A :=
  V.inverseCoeff (u.comp (project σ V μ))

theorem entry_test {r : ℕ} (σ : (splitTorus K r).Hom G.frobeniusTwist)
    (V : G.frobeniusTwist.Representation M) (μ : Lattice r) (u : M →ₗ[K] K) :
    V.TestMap G.frobeniusTwist.leftRegular.rep (entry σ V μ u) :=
  (Representation.intertwines_test _ _ _).mp (V.inverseCoeff_left _)

omit [CharP K 2] [CharP L 2] [IsAlgClosed L] in
theorem scalar_comp (u : M →ₗ[K] K) (π : M →ₗ[K] M) (x : L ⊗[K] M) :
    scalar L (u.comp π) x = scalar L u (π.baseChange L x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul c x => rw [scalar_tmul,LinearMap.baseChange_tmul,scalar_tmul]; rfl

namespace Form
variable (p : Form V Z) (hs : Matches F σ)
include hs

theorem entry_value (d : F.Data) (μ : F.P) (u : M →ₗ[K] K) (x : M)
    (g : (G.extendField L).Point L) :
    GroundSection.evaluate G L (entry σ V μ u x) g =
      scalar L u (p.e ((d.split Z).proj μ
        (Z.onPoints g⁻¹ (p.e.symm ((1:L) ⊗ₜ[K] x))))) := by
  rw [GroundSection.evaluate_apply,entry,Representation.inverseCoeff]
  change (G.frobeniusTwist.restrictPoint L L ((G.relativeFrobenius.scalarExtension L).point g)).eval
    (G.frobeniusTwist.σ _) = _
  rw [← Point.inv_eval,V.coeff_test,scalar_comp,← p.project_eq hs,p.act,
    p.e.apply_symm_apply,← map_inv,← map_inv]

include p in
theorem entry_mem {μ : F.P} (h : d.W Z (d.height μ) = ⊤) (con : d.ContractsBoth)
    (u : M →ₗ[K] K) (x : M) : entry σ V μ u x ∈ GroundSection.induced d μ := by
  have hz : p.e.symm ((1:L) ⊗ₜ[K] x) ∈ d.W Z (d.height μ) := h.ge Submodule.mem_top
  constructor
  · intro g a ha
    rw [p.entry_value hs d,p.entry_value hs d,mul_inv_rev,inv_inv,map_mul,mul_apply_eq_comp,
      (d.split Z).lower_proj (con.rational Z).2 (hz g⁻¹) ha rfl]
  intro g t ht
  rw [p.entry_value hs d,p.entry_value hs d,mul_inv_rev,inv_inv,map_mul,mul_apply_eq_comp,
    (d.split Z).torus_proj ht,p.smul,map_smul,smul_eq_mul]

end Form

end
end PhaseTwo.GroundFiltration
