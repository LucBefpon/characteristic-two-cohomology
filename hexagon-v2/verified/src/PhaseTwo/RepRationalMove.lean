import PhaseTwo.RepMotion

/-!
# Equality up to Borel conjugacy

A rational map in either direction gives kernel inclusion after
Borel translates. Equality of the global differential ranks turns
this into equality, independently of the map's direction.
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
open CharTwo.AffineGroup.AlgebraAction CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Orbit
open Module

variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {X : G.AlgebraAction B} {x : B →ₐ[K] K} {Y : G.AlgebraAction C} {y : C →ₐ[K] K}

theorem comparable_kernels (red : G.Reductive) (x : Null G) (g : G.Point K)
    (ho : OpenAt F (expPoint red (tr x g)).val) (h : OrbitRational red x) :
    ∃ b ∈ F.plus, ∃ c ∈ F.plus,
      let L := (G.model.ad (tr (tr x g) b).val).ker
      let I := (diffOp (expPoint red (tr (tr x g) c)).val).ker
      L ≤ I ∨ I ≤ L := by
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  let X := closureAction red.smooth x.property
  let Y := groupAction red x
  let p := move X (atRep x.property) g
  let q := move Y (groupPoint red x) g
  have hx (b : G.Point K) : (X.orbitDifferential (move X p b)).ker =
      (G.model.ad (tr (tr x g) b).val).ker := by
    rw [tr_mul]
    unfold p
    rw [move_mul,model_differential red.smooth (moved_cone_model red x (b * g)),
      coneDifferential_ker]
  have hy (c : G.Point K) : (Y.orbitDifferential (move Y q c)).ker =
      (diffOp (expPoint red (tr (tr x g) c)).val).ker := by
    rw [tr_mul]
    unfold q
    rw [move_mul,model_differential red.smooth (moved_group_model red x (c * g)),
      atE,involutionDifferential_ker]
    rfl
  obtain ⟨hx',hy'⟩ := paired_detects red x g ho
  rcases h with h|h
  · obtain ⟨c,hc,b,hb,he⟩ := rational_borel_kernel red hy' hx' h
    refine ⟨b,hb,c,hc,Or.inl ?_⟩
    rw [← hx b,← hy c]
    exact he
  obtain ⟨b,hb,c,hc,he⟩ := rational_borel_kernel red hx' hy' h
  refine ⟨b,hb,c,hc,Or.inr ?_⟩
  rw [← hx b,← hy c]
  exact he

theorem conjugate_kernel_dim (red : G.Reductive) (x : Null G) (b c : G.Point K) :
    finrank K (G.model.ad (tr x b).val).ker =
      finrank K (diffOp (expPoint red (tr x c)).val).ker := by
  let := G.finite_lie
  rw [paired_kernel_dimension]
  have aux (g : G.Point K) : finrank K (G.model.ad (tr x g).val).ker =
      finrank K (G.model.ad x.val).ker := by
    have he := cone_rank_conjugate red.smooth (tr x g).property x.property g rfl
    rw [OrbitRank.sameRank (coneDifferential_ker red.smooth _ _),
      OrbitRank.sameRank (coneDifferential_ker red.smooth _ _)] at he
    have hl := (G.model.ad (tr x g).val).finrank_range_add_finrank_ker
    have hr := (G.model.ad x.val).finrank_range_add_finrank_ker
    omega
  exact (aux b).trans (aux c).symm

theorem rational_move (red : G.Reductive) (x : Null G) (g : G.Point K)
    (ho : OpenAt F (expPoint red (tr x g)).val) (h : OrbitRational red x) :
    ∃ a ∈ F.plus, ∀ v, G.model.ad (tr x g).val v = 0 →
      localAd (expPoint red (tr x g)).val (localAd a v) = localAd a v := by
  let := G.finite_lie
  let z := tr x g
  obtain ⟨b,hb,c,hc,he⟩ := comparable_kernels red x g ho h
  have hd := conjugate_kernel_dim red z b c
  have heq : (G.model.ad (tr z b).val).ker = (diffOp (expPoint red (tr z c)).val).ker := by
    rcases he with ht|ht
    · exact Submodule.eq_of_le_of_finrank_le ht hd.ge
    exact (Submodule.eq_of_le_of_finrank_le ht hd.le).symm
  refine ⟨c⁻¹ * b,F.plus.mul_mem (F.plus.inv_mem hc) hb,?_⟩
  intro v hv
  have h' : localAd b v ∈ (G.model.ad (tr z b).val).ker := by
    rw [LinearMap.mem_ker]
    change G.model.ad (localAd b z.val) _ = 0
    rw [AffineGroup.localAd_ad,hv,map_zero]
  have hz : (expPoint red (tr z c)).val = c * (expPoint red z).val * c⁻¹ :=
    expPoint_equivariant red c z
  rw [heq,mem_diff_kernel,hz] at h'
  have ht := congrArg (localAd c⁻¹) h'
  simpa only [← localAd_mul,mul_assoc,inv_mul_cancel_left] using ht


end PhaseTwo.Rep
