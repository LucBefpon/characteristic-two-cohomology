import PhaseTwo.ManuscriptOrbitFactor
import PhaseTwo.ManuscriptOrbitOpen
import PhaseTwo.ManuscriptOrbitCover
import PhaseTwo.DLineTangent
import CharTwo.VertexOrbitRank

/-!
# Dimension counts for the Borel maps

Compute the tangent excess from the two orbit maps. On the moving Levi
the image in the tangent of the Borel stabilizer has at least the
expected dimension, by the restricted rank theorem for the cascade.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex CharTwo.Highest CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Levi
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart
open Module

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C M : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing M] [Algebra K M] [Algebra.FiniteType K M]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {n : G.Point K}
    {L : AffineGroup K M} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
    {e : FL.P ≃ₗ[ℤ] F.P} {w : F.P ≃ₗ[ℤ] F.P}
    {X : G.AlgebraAction B} {y : B →ₐ[K] K} {Y : G.AlgebraAction C} {z : C →ₐ[K] K}
    {U V : G.SubgroupEquations} {red : G.Reductive} {D f : ℕ}

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem tangent_stabilizer (X : G.AlgebraAction B) (y : B →ₐ[K] K) :
    tangent (X.schemeStabilizer y) = (X.orbitDifferential y).ker := by
  ext v
  rw [DLine.tangent_equations]
  simp only [Cartier.tangent_inv]
  rfl

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem tangent_eq (h : U.ideal = V.ideal) : tangent U = tangent V :=
  le_antisymm (tangent_le h.ge) (tangent_le h.le)

theorem Cover.tangent_excess [Algebra.FiniteType K C] (h : Cover red F D f X y Y z) :
    finrank K (tangent (X.schemeStabilizer y)) =
      finrank K (subgroupLie (X.stabilizer y)) + f := by
  let := G.finite_lie
  let := red.domain
  let Q := Y.coverAction z red.smooth
  have he : (Q.schemeStabilizer (Y.coverPoint z)).ideal = (closed (X.stabilizer y)).ideal := by
    rw [show Q = _ from rfl,h.row.cover_stabilizer_radical red.smooth,
      h.stabilizer,X.stabilizer_radical]
    rfl
  have h₁ := (Y.orbitDifferential z).finrank_range_add_finrank_ker
  have h₂ := (Q.orbitDifferential (Y.coverPoint z)).finrank_range_add_finrank_ker
  rw [show Q = _ from rfl,h.row.cover_rank red.smooth] at h₂
  rw [← h.stabilizer,tangent_stabilizer,← tangent_closed,← tangent_eq he,tangent_stabilizer]
  have h₃ := h.rank
  omega

omit [Algebra.FiniteType K A] in
theorem fixed_rank (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) :
    finrank K (subgroupLie (fixed_torus F n)) + r_w w = F.rank := by
  obtain ⟨s,π,hπ,hker,ht⟩ := fixed_quotient hn (action_involutive hn ((invol_iff _).mp hi))
  have hk : π.ker = antiFixed w := by
    ext a
    rw [LinearMap.mem_ker,hker,mem_antiFixed]
  have h₁ : finrank ℤ F.P = F.rank := (finrank_pi ℤ).trans (Fintype.card_fin _)
  have h₂ : finrank ℤ (CharTwo.Lattice s) = s := (finrank_pi ℤ).trans (Fintype.card_fin _)
  have hr := π.finrank_range_add_finrank_ker
  rw [hk,LinearMap.range_eq_top.mpr hπ,finrank_top,h₁,h₂] at hr
  rw [← ht,Torus.lie_rank]
  exact hr

omit [Algebra.FiniteType K A] [Algebra.FiniteType K M] [IsAlgClosed K] [CharP K 2] in
theorem moving_rank (h : RootPosition d ι dL e w) : dL.t₀ ≤ a_w w := by
  let p := ((LinearMap.toMatrix' e.toLinearMap).map (Int.castRingHom (ZMod 2))).mulVecLin
  let q := ((LinearMap.toMatrix' e.symm.toLinearMap).map (Int.castRingHom (ZMod 2))).mulVecLin
  have hp (i : FL.P) : p (OrbitLattice.reduce i) = OrbitLattice.reduce (e i) := by
    rw [show p = _ from rfl,OrbitLattice.reduce_mulVec,Matrix.mulVecLin_apply,
      LinearMap.toMatrix'_mulVec]
    rfl
  have hq (i : F.P) : q (OrbitLattice.reduce i) = OrbitLattice.reduce (e.symm i) := by
    rw [show q = _ from rfl,OrbitLattice.reduce_mulVec,Matrix.mulVecLin_apply,
      LinearMap.toMatrix'_mulVec]
    rfl
  have hi : Function.Injective p := by
    apply Function.LeftInverse.injective (g := q)
    intro i
    obtain ⟨a,rfl⟩ := OrbitLattice.reduce_surjective i
    rw [hp,hq,e.symm_apply_apply]
  have hs : ∀ v ∈ (diffMod2 dL.w₀).range, p v ∈ (diffMod2 w).range := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨a,rfl⟩ := OrbitLattice.reduce_surjective v
    exact ⟨OrbitLattice.reduce (e a),by
      rw [diffMod2_reduce,diffMod2_reduce,hp,map_sub,h.longest]⟩
  exact LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective (p.restrict hs) from fun _ _ he =>
      Subtype.ext (hi (congrArg Subtype.val he)))

theorem borel_lower (F : G.Flag) (d : F.Data) :
    F.rank + d.N ≤ finrank K (subgroupLie F.plus) := by
  let := G.finite_lie
  let U := subgroupLie F.T.τ.range
  let M := (↥d.roots → K)
  let p : (U × M) →ₗ[K] G.lie :=
    (U.subtype.comp (LinearMap.fst K U M)) +
      (Fintype.linearCombination K d.orbitPositive).comp (LinearMap.snd K U M)
  have hm (x : U × M) : p x ∈ subgroupLie F.plus := by
    apply Submodule.add_mem _ (Hull.lie_le F.torus_plus x.1.property)
    change Fintype.linearCombination K d.orbitPositive x.2 ∈ _
    rw [Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (d.orbitPositive_spec i).1
  have hi : Function.Injective p := by
    apply (injective_iff_map_eq_zero p).mpr
    rintro ⟨t,v⟩ hv
    change t.val + Fintype.linearCombination K d.orbitPositive v = 0 at hv
    have he : v = 0 := by
      funext i
      have h := congrArg (d.weightProj i.val) hv
      rw [map_zero,map_add,d.weightProj_other ((d.positive _).mp i.property).1
        (F.T.tangent_weight_zero t.property),zero_add,
        d.orbit_proj_same Subtype.val_injective (fun j => (d.orbitPositive_spec j).2.2)] at h
      exact (smul_eq_zero.mp h).resolve_right (d.orbitPositive_spec i).2.1
    subst v
    rw [map_zero,add_zero] at hv
    exact Prod.ext (Subtype.ext hv) rfl
  have h := LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective (p.codRestrict (subgroupLie F.plus) hm) from
      fun _ _ he => hi (congrArg Subtype.val he))
  dsimp only [M,U] at h
  rw [finrank_prod,F.T.lie_rank,finrank_pi,Fintype.card_coe] at h
  exact h

end PhaseTwo.ManuscriptOrbit
