import PhaseTwo.ManuscriptOrbitJetLongest

/-!
# The weight-zero contribution to the quadratic obstruction

The torus centralizer in the connected reduced centralizer of n has
Lie algebra given by the intersection with the moving Lie algebra.
Thus the excess in the moving directions is exactly the tangent excess
of the longest lift in the moving Levi.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.Local.Jet CharTwo.Symbol.Jets
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart Module

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {n : G.Point K}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P}

theorem moving_intersection (red : G.Reductive) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) :
    subgroupLie (central n) ⊓ subgroupLie (moving_group F n) =
      subgroupLie (central n ⊓ moving_group F n) := by
  obtain ⟨s,π,hπ,_,hτ⟩ := fixed_quotient hn (action_involutive hn ((invol_iff _).mp hi))
  let T := subtorus F.T hπ
  have ht : T.τ.range ≤ central n := by rw [show T.τ.range = _ from hτ]; exact inf_le_right
  have hm : moving_group F n = T.central ⊤ := by rw [moving_group,← hτ,Torus.central_top]
  refine le_antisymm ?_ (le_inf (lie_mono inf_le_left) (lie_mono inf_le_right))
  intro v hv
  have hc : v ∈ subgroupLie (T.central (central n)) :=
    (T.central_lie (Hull.centralizer_closed _) (centralizer_connected red hi) ht).mpr
      ⟨hv.1,T.central_weight (hm ▸ hv.2)⟩
  apply lie_mono _ hc
  refine le_inf (T.central_le _) ?_
  rw [hm,Torus.central_top]
  exact subset_neutral (T.central_commutes _) (T.central_connected _) (Subgroup.one_mem _)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem lift_central (H : Subgroup (G.Point K)) (hc : G.Closed (H : Set (G.Point K)))
    (hm : n ∈ H) :
    (central (Hull.member H hm)).map (Hull.embed H) = central n ⊓ H := by
  ext g
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr ?_, (Hull.rational H hc).le ⟨_,rfl⟩⟩
    exact (Subgroup.mem_centralizer_singleton_iff.mp hx).map (Hull.embed H)
  intro h
  obtain ⟨x,rfl⟩ := (Hull.rational H hc).symm.le h.2
  refine ⟨x,Subgroup.mem_centralizer_singleton_iff.mpr ?_,rfl⟩
  apply Hull.point_inj H
  rw [map_mul,map_mul,Hull.incl_member]
  exact (Subgroup.mem_centralizer_singleton_iff.mp h.1).eq

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem transfer_rank {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {i : V →ₗ[K] W} (hi : Function.Injective i)
    {U : Submodule K V} {S : Submodule K W} (hs : S ≤ i.range)
    (h : ∀ v, i v ∈ S ↔ v ∈ U) : finrank K U = finrank K S := by
  have he : (i.comp U.subtype).range = S := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      exact (h v).mpr v.property
    intro hx
    obtain ⟨v,rfl⟩ := hs hx
    exact ⟨⟨v,(h v).mp hx⟩,rfl⟩
  rw [← he]
  have hi' : Function.Injective (i.comp U.subtype) := hi.comp U.subtype_injective
  exact (LinearMap.finrank_range_of_inj hi').symm

theorem moving_excess (red : G.Reductive) (d : F.Data) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) :
    finrank K (movingSum F n) = finrank K (subgroupLie (central n)) + f_w w := by
  let := G.finite_lie
  let L := moving_group F n
  obtain ⟨redL,_,_,hm,FL,dL,e,hp,hi'⟩ := moving_data red d hn ((invol_iff _).mp hi)
  let m := Hull.member L hm
  have him : m^2 = 1 := by
    apply Hull.point_inj L
    rw [map_pow,map_one,show (Hull.incl L).point m = n from rfl,hi]
  have hin := (Hull.incl L).inj_tangent (Hull.onto L)
  have hker : finrank K (diffOp m).ker = finrank K (movingKernel F n) := by
    refine transfer_rank (U := (diffOp m).ker) (S := movingKernel F n) hin
      (inf_le_left.trans (Hull.tangent L).symm.le) ?_
    intro v
    rw [movingKernel,Submodule.mem_inf,mem_diff_kernel,mem_diff_kernel]
    have hv := (Hull.tangent L).le (LinearMap.mem_range_self (Hull.incl L).tangent v)
    rw [and_iff_right hv,← show (Hull.incl L).point m = n from rfl,← Hom.adjoint_map,
      hin.eq_iff]
  have hint : subgroupLie (central n) ⊓ movingKernel F n =
      subgroupLie (central n ⊓ L) := by
    rw [← moving_intersection red hn hi]
    exact le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_left))
      (le_inf inf_le_left (le_inf inf_le_right
        (inf_le_left.trans (le_sup_left.trans (movingSum_le F n)))))
  have hj : finrank K (subgroupLie (central m)) =
      finrank K ↥(subgroupLie (central n) ⊓ movingKernel F n) := by
    refine transfer_rank (U := subgroupLie (central m))
      (S := subgroupLie (central n) ⊓ movingKernel F n) hin
      ((inf_le_right.trans inf_le_left).trans (Hull.tangent L).symm.le) ?_
    intro v
    rw [hint,← lift_central L (neutral_closed (Hull.centralizer_closed _)) hm]
    exact Hull.tangent_iff L _ v
  have he := longest_excess redL hi' him
  rw [hker,hj,conjugate_defect hp] at he
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (subgroupLie (central n)) (movingKernel F n)
  rw [movingSum]
  omega

theorem tangent_pairs (red : G.Reductive) (d : F.Data)
    (hw : WeylInvolution d w) (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) :
    finrank K (diffOp n).ker =
      finrank K (subgroupLie (central n)) + f_w w + (Omega d w).card := by
  rw [pair_count red d hw hn hi,moving_excess red d hn hi]

end PhaseTwo.ManuscriptOrbit
