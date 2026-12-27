import PhaseTwo.ManuscriptMinusculePinned
import CharTwo.HighestStabilizers

/-!
# Evaluating a normalized weight vector at the long representative
-/
namespace PhaseTwo.ManuscriptMinuscule
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.Highest CharTwo.Spin
open _root_.PhaseTwo.Manuscript.Parabolic
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c μ lam ν : F.P} {x y f : A}

open CharTwo.AffineGroup.Cartier

theorem orthogonal (red : G.Reductive) (hx : x ∈ d.inducedSpace lam)
    (hw : x ∈ d.weights.eig G.regularL μ) (hne : μ ≠ lam) :
    G.regular x 1 = 0 := by
  by_contra hz
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hne
  have hu : G.regularL (F.T.τ t) x = (character μ t : K) • x :=
    (hw _ ⟨t,rfl⟩).trans (congrArg (· • x) (F.T.χ_apply _ _))
  have hv := ((induced_iff (G.separating_of_smooth red.smooth)).mp hx).1 t⁻¹
  have he : G.regular (G.regularL (F.T.τ t) x) 1 =
      G.regular (G.regularR (F.T.τ t⁻¹) x) 1 := by
    rw [G.regular_left,G.regular_right,map_inv,mul_one,one_mul]
  rw [hu,hv,character_neg,character_inv,inv_inv,map_smul,map_smul,Pi.smul_apply,
    Pi.smul_apply,smul_eq_mul,smul_eq_mul] at he
  exact ht (Units.ext (mul_right_cancel₀ hz he))

open CharTwo.Extension.Rigidity
variable (hp : Pinned p) (hm : IsMinuscule d lam) (hf : F.Minor lam f)

include hp hm hf
theorem Chain.at_long (h : Chain p lam f μ x) :
    (cascade p).n.eval x = if μ = d.w₀ lam then 1 else 0 := by
  have h' := h.long hp hm hf
  obtain ⟨hsq,_,_,_⟩ := (cascade p).manuscript hp.red
  have hi : (cascade p).n⁻¹ = (cascade p).n :=
    inv_eq_of_mul_eq_one_right (by simpa only [sq] using hsq)
  have he : (cascade p).n.eval x = G.regular (G.regularL (cascade p).n x) 1 := by
    rw [G.regular_left,mul_one,hi];rfl
  rw [he]
  split_ifs with hu
  · have ht := h'.first hm (by rw [hu,w0_involutive hp.red F d])
    rw [ht,G.regular_apply,Point.one_eval,Algebra.algebraMap_self_apply,hf.norm]
  obtain ⟨hx,hw⟩ := h'.weight hp.red hm hf
  exact orthogonal hp.red hx hw (fun e => hu ((w0_involutive hp.red F d μ).symm.trans
    (congrArg d.w₀ e)))

end
end PhaseTwo.ManuscriptMinuscule
