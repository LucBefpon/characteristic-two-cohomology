import PhaseTwo.GroundFiltrationAlgebra
import PhaseTwo.GroundFiltrationEntry
import PhaseTwo.SplitFieldChart

/-! # Untwisted matrix coefficients for a split torus over the ground field -/

noncomputable section
namespace PhaseTwo.NormalSplit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K L A B U : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing U] [Algebra L U]
    {G : AffineGroup K A} {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction U}
    {F : (G.extendField L).Flag} {d : F.Data} {σ : (splitTorus K F.rank).Hom G}
    {f : B →+* U} (hb : Scalar.Extends K L f)
    (hx : ∀ b, Y.ρ (f b) = hb.coactionMap A (X.ρ b))
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)

open Representation AddMonoidAlgebra GroundFiltration

theorem parameter_eval {r : ℕ} (K : Type) [Field K] [Algebra K L] (b : Lattice r)
    (t : TorusPoints L r) :
    (UpperField.parameter K t).eval ((1:L) ⊗ₜ[K] single b (1:K)) = (character b t : L) := by
  rw [UpperField.parameter,restrictPoint_symm_one]
  change SplitMap.eval K t (single b (1:K)) = _
  rw [SplitMap.eval_single,one_smul]
  rfl

def project {r : ℕ} (σ : (splitTorus K r).Hom G) (X : G.AlgebraAction B) (μ : Lattice r) :
    B →ₗ[K] B := operator X.rep σ (read K μ)

include hx in
theorem onTest (g : (G.extendField L).Point L) (x : U) :
    X.rep.onTest L (G.restrictPoint L L g) (hb.equiv.symm x) =
      hb.equiv.symm (Y.rep.onPoints g x) := by
  apply hb.equiv.injective
  rw [onTest_scalar hb hx,hb.equiv.apply_symm_apply,hb.equiv.apply_symm_apply,Y.act_rep]

variable [CharP L 2] [IsAlgClosed L]
include hx hs

theorem coefficient (u : B →ₗ[K] K) {x : U} {ν : F.P} (hx' : x ∈ d.weight Y.rep ν) :
    (pulled X.rep σ u).baseChange L (hb.equiv.symm x) =
      scalar L u (hb.equiv.symm x) ⊗ₜ[K] single ν (1:K) := by
  let := splitTorus_finiteType K F.rank
  apply ((splitTorus K F.rank).extendField L).separating_of_smooth
    (Smooth.extendField (G := splitTorus K F.rank) L (splitTorus_smooth K F.rank))
  intro g
  obtain ⟨t,rfl⟩ := UpperField.squared_surjective K g
  change (UpperField.parameter K (t*t)).eval _ = (UpperField.parameter K (t*t)).eval _
  have he := (d.weights.mem_eig _).mp hx' (F.T.τ (t*t)) ⟨t*t,rfl⟩
  rw [pulled_point,← σ.scalarExtension_point L,hs,onTest hb hx,he,map_smul,map_smul,
    ← Scalar.smul_one,map_smul,parameter_eval]
  change F.T.χ ν (F.T.τ (t*t)) * scalar L u (hb.equiv.symm x) = _
  rw [F.T.χ_apply,mul_comm]
  rfl

open scoped Classical in
theorem weight_project (μ : F.P) {x : U} {ν : F.P} (hx' : x ∈ d.weight Y.rep ν) :
    (project σ X μ).baseChange L (hb.equiv.symm x) = hb.equiv.symm ((d.split Y.rep).proj μ x) := by
  apply scalar_ext
  intro u
  rw [project,operator_scalar,coefficient hb hx hs u hx',scalar_tmul,read_single]
  by_cases h : ν = μ
  · subst ν
    rw [(d.split Y.rep).proj_same hx',ite_eq_left rfl,one_smul]
  rw [(d.split Y.rep).proj_other (Ne.symm h) hx',map_zero,map_zero,ite_eq_right h,zero_smul]

theorem project_eq (d : F.Data) (μ : F.P) (x : U) :
    (project σ X μ).baseChange L (hb.equiv.symm x) = hb.equiv.symm ((d.split Y.rep).proj μ x) := by
  rw [← (d.split Y.rep).sum_proj x,map_sum,map_sum,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun i _ =>
    weight_project hb hx hs μ ((d.split Y.rep).weight_proj i x))

end PhaseTwo.NormalSplit
