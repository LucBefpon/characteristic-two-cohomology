import PhaseTwo.DLineCentral
import PhaseTwo.RepKernel

/-! # The pointwise and linewise readings of the orbit test -/

namespace PhaseTwo.DLine
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint Polynomial
open CharTwo.AstraSprint.Lines CharTwo.Extension.Splitting CharTwo.Extension.Integration
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]


open CharTwo.AstraSprint.TheoremD CharTwo.Extension.OrbitGeometry

variable (red : G.Reductive) (x : Null G)

def FixesAt (t : K) : Prop :=
  ∀ v : G.lie, G.model.ad x.val v = 0 →
    localAd ((curve red x).point (linePoint K t)) v = v

theorem fixes_zero : FixesAt red x 0 := by
  intro v _
  rw [at_scalar,line_zero,localAd_one]

omit [IsAlgClosed K] in
theorem ker_scale {t : K} (ht : t ≠ 0) : (G.model.ad (scale x t).val).ker =
    (G.model.ad x.val).ker := by
  ext v
  change G.model.ad (t • x.val) v = 0 ↔ G.model.ad x.val v = 0
  rw [G.model.ad_symm,G.model.ad_symm x.val,map_smul,smul_eq_zero]
  simp only [ht,false_or]

theorem fixes_iff_scale {t : K} (ht : t ≠ 0) :
    FixesAt red x t ↔ FixesKernelAt red (scale x t) := by
  have hk : ∀ v, G.model.ad (scale x t).val v = 0 ↔ G.model.ad x.val v = 0 := by
    intro v
    rw [← LinearMap.mem_ker,ker_scale x ht,LinearMap.mem_ker]
  constructor
  · intro h v hv
    have he := h v ((hk v).mp hv)
    rw [at_scalar] at he
    exact he
  intro h v hv
  rw [at_scalar]
  exact h v ((hk v).mpr hv)

theorem nonzero_scalar {t : K} (ht : t ≠ 0) :
    FixesAt red x t ↔ FixesKernelAt red x := by
  obtain ⟨g,hg⟩ := Rep.scalable red x.property (Units.mk0 t ht)
  have he : scale x t = tr x g := Subtype.ext hg.symm
  rw [fixes_iff_scale red x ht,he,Rep.fixes_kernel_tr]

theorem all_scalars : (∀ t, FixesAt red x t) ↔ FixesKernelAt red x := by
  refine ⟨fun h => (nonzero_scalar red x one_ne_zero).mp (h 1),fun h t => ?_⟩
  by_cases ht : t = 0
  · exact ht.symm ▸ fixes_zero red x
  exact (nonzero_scalar red x ht).mpr h

theorem orbit_tests : List.TFAE [
    FixesKernelAt red x, ∀ t, FixesAt red x t,
    ∃ g, ∀ t, FixesAt red (tr x g) t,
    ∀ g t, FixesAt red (tr x g) t,
    ∃ g t, t ≠ 0 ∧ FixesAt red (tr x g) t,
    ∀ (g : G.Point K) (t : K), t ≠ 0 →
      (G.model.ad (tr x g).val).ker =
        (diffOp ((curve red (tr x g)).point (linePoint K t))).ker] := by
  tfae_have 2 ↔ 1 := all_scalars red x
  tfae_have 1 → 6 := by
    intro h g t ht
    have he := (nonzero_scalar red (tr x g) ht).mpr ((Rep.fixes_kernel_tr red x g).mpr h)
    rw [at_scalar,← ker_scale (tr x g) ht]
    exact (Rep.fixes_kernel_iff_eq red _).mp ((fixes_iff_scale red _ ht).mp he)
  tfae_have 6 → 4 := by
    intro h g t
    by_cases ht : t = 0
    · exact ht.symm ▸ fixes_zero red (tr x g)
    intro v hv
    apply (Rep.mem_diff_kernel _ _).mp
    rw [← h g t ht]
    exact hv
  tfae_have 4 → 3 := fun h => ⟨1,h 1⟩
  tfae_have 3 → 5 := by
    rintro ⟨g,hg⟩
    exact ⟨g,1,one_ne_zero,hg 1⟩
  tfae_have 5 → 1 := by
    rintro ⟨g,t,ht,h⟩
    exact (Rep.fixes_kernel_tr red x g).mp ((nonzero_scalar red _ ht).mp h)
  tfae_finish

theorem all_lines : ExpActsTriviallyOnKerAd red ↔ ∀ x t, FixesAt red x t := by
  constructor
  · intro h z t v hv
    rw [at_scalar]
    exact h z v hv t
  intro h z v hv t
  have he := h z t v hv
  rw [at_scalar] at he
  exact he


end
end PhaseTwo.DLine
