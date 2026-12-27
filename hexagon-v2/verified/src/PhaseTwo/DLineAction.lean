import PhaseTwo.DLineAdjoint

/-! # The action on the bracket kernel over arbitrary test algebras -/

namespace PhaseTwo.DLine
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint Polynomial
open CharTwo.AstraSprint.Lines CharTwo.Extension.Splitting CharTwo.Extension.Integration
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]


open CharTwo.AstraSprint.TheoremD

variable (red : G.Reductive) (x : Null G)

def FixesOnTests : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (p : (additiveLine K).Point R)
    (v : A →ₗ[K] R), DerivesAt (1 : G.Point R) v → CommutesWith x.val v →
      G.adj ((curve red x).point p)⁻¹ v = v

theorem acts_on_tests : FixesKernelAt red x ↔ FixesOnTests red x := by
  constructor
  · intro h R _ _ p v hv hc
    apply test_fixed (curve red x) (additiveLine_separating K) v _ p
    intro t
    rw [← base_inv,adj_base]
    apply LinearMap.ext
    intro a
    apply AffineGroup.Representation.dual_ext (K := K)
    intro u
    let z : G.lie := ⟨Dual.ofLin G (u.comp v),hv.specialize u⟩
    have he : localAd ((curve red x).point t) z = z := by
      rw [← linePoint_eval t]
      exact (all_scalars red x).mpr h _ _ (bracket_specialize hv hc u)
    exact congrArg (fun y : G.lie => y.val.lin a) he
  intro h v hv
  have he := h K (linePoint K 1) v.val.lin v.property ((field_bracket x.val v).mpr hv)
  rw [at_scalar,line_one] at he
  have hh := G.adj_base (R := K) (expPoint red x).val⁻¹ v.val.lin
  rw [show base K (expPoint red x).val⁻¹ = (expPoint red x).val⁻¹ from rfl,he] at hh
  apply Subtype.ext
  apply Dual.ext
  intro a
  exact LinearMap.congr_fun hh.symm a


end
end PhaseTwo.DLine
