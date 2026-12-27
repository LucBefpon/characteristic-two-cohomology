import PhaseTwo.RepMovingPoint

/-!
# The paired infinitesimal stabilizers

The orbit rank comparison applies on every orbit. Thus either of
the two kernel inclusions suffices for equality.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration

open CharTwo.AstraSprint.Orbit
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD

open Module

theorem paired_kernel_dimension (red : G.Reductive) (x : Null G) :
    finrank K (diffOp (expPoint red x).val).ker = finrank K (G.model.ad x.val).ker := by
  let := G.finite_lie
  have hr := orbit_differential_rank red x
  rw [OrbitRank.sameRank (involutionDifferential_ker red.smooth _ _),
    OrbitRank.sameRank (coneDifferential_ker red.smooth _ _)] at hr
  let D := diffOp (expPoint red x).val
  change finrank K D.range = finrank K (G.model.ad x.val).range at hr
  change finrank K D.ker = _
  have hD := D.finrank_range_add_finrank_ker
  have hA := (G.model.ad x.val).finrank_range_add_finrank_ker
  omega

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem mem_diff_kernel (n : G.Point K) (v : G.lie) :
    v ∈ (diffOp n).ker ↔ localAd n v = v := by
  rw [diffOp_eq_sub,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,
    sub_eq_zero,eq_comm]

theorem fixes_kernel_iff_eq (red : G.Reductive) (x : Null G) :
    FixesKernelAt red x ↔ (G.model.ad x.val).ker = (diffOp (expPoint red x).val).ker := by
  let := G.finite_lie
  constructor
  · intro h
    apply Submodule.eq_of_le_of_finrank_le _ (paired_kernel_dimension red x).le
    exact fun v hv => (mem_diff_kernel _ _).mpr (h v hv)
  intro he v hv
  apply (mem_diff_kernel _ _).mp
  rw [← he]
  exact hv

theorem fixes_kernel_iff_reverse (red : G.Reductive) (x : Null G) :
    FixesKernelAt red x ↔
      ∀ v, localAd (expPoint red x).val v = v → G.model.ad x.val v = 0 := by
  let := G.finite_lie
  rw [fixes_kernel_iff_eq]
  constructor
  · intro he v hv
    apply LinearMap.mem_ker.mp
    rw [he]
    exact (mem_diff_kernel _ _).mpr hv
  intro h
  symm
  apply Submodule.eq_of_le_of_finrank_le _ (paired_kernel_dimension red x).ge
  exact fun v hv => h _ ((mem_diff_kernel _ _).mp hv)

theorem fixes_kernel_tr (red : G.Reductive) (x : Null G) (g : G.Point K) :
    FixesKernelAt red (tr x g) ↔ FixesKernelAt red x := by
  refine ⟨fun h => ?_,fun h => h.translate g⟩
  have ha : FixesKernelAt red (tr (tr x g) g⁻¹) := h.translate g⁻¹
  rwa [tr_cancel] at ha

variable {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    {L : AffineGroup K B} {ι : L.Hom G}

omit [IsAlgClosed K] in
theorem tangent_bracket (ι : L.Hom G) (z v : L.lie) :
    ι.tangent (L.model.ad z v) = G.model.ad (ι.tangent z) (ι.tangent v) := by
  apply Subtype.ext
  change ι.dual (L.model.ad z v).val = _
  rw [L.model_ad,G.model_ad,map_add,map_mul,map_mul]
  rfl

theorem fixes_kernel_descend (red : G.Reductive) (redL : L.Reductive)
    (hι : IsLevi ι) (z : Null L) (h : FixesKernelAt red (lieImage ι z)) :
    FixesKernelAt redL z := by
  intro v hv
  apply ι.inj_tangent hι.1
  rw [Hom.adjoint_map,← expPoint_levi redL red ι hι z]
  apply h
  change G.model.ad (ι.tangent z.val) (ι.tangent v) = 0
  rw [← tangent_bracket,hv,map_zero]

theorem fixes_kernel_range (red : G.Reductive) (redL : L.Reductive)
    (hι : IsLevi ι) (z : Null L) (h : FixesKernelAt redL z)
    {v : G.lie} (hv : v ∈ ι.tangent.range)
    (hf : localAd (expPoint red (lieImage ι z)).val v = v) :
    G.model.ad (lieImage ι z).val v = 0 := by
  obtain ⟨v,rfl⟩ := hv
  have he : localAd (expPoint redL z).val v = v := by
    apply ι.inj_tangent hι.1
    rw [Hom.adjoint_map,← expPoint_levi redL red ι hι z]
    exact hf
  change G.model.ad (ι.tangent z.val) (ι.tangent v) = 0
  rw [← tangent_bracket,(fixes_kernel_iff_reverse redL z).mp h _ he,map_zero]


end PhaseTwo.Rep
