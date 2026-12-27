import PhaseTwo.ManuscriptOrbitJetCount
import PhaseTwo.ManuscriptOrbitCascadeCover

/-!
# Tangent defect in the moving Levi

The longest lift has an open Borel orbit by detection on the whole
involution locus. Its tangent defect follows from the cover calculation.
Both lattice ranks are unchanged by the character identification.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open CharTwo.Extension.WeylInvolutions CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart Module

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

variable {K A M : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing M] [Algebra K M] [Algebra.FiniteType K M]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {n : G.Point K}
    {L : AffineGroup K M} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
    {e : FL.P ≃ₗ[ℤ] F.P} {w : F.P ≃ₗ[ℤ] F.P} {u : FL.P ≃ₗ[ℤ] FL.P}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K M] in
theorem conjugate_bounds (h : ∀ a, e (u a) = w (e a)) :
    r_w u ≤ r_w w ∧ a_w u ≤ a_w w := by
  constructor
  · have hm : ∀ a ∈ antiFixed u, e.toLinearMap a ∈ antiFixed w := by
      intro a ha
      rw [mem_antiFixed] at ha ⊢
      rw [LinearEquiv.coe_coe,← h,ha,map_neg]
    exact LinearMap.finrank_le_finrank_of_injective
      (show Function.Injective (e.toLinearMap.restrict hm) from
        fun _ _ he => Subtype.ext (e.injective (congrArg Subtype.val he)))
  let p := ((LinearMap.toMatrix' e.toLinearMap).map (Int.castRingHom (ZMod 2))).mulVecLin
  have hp (i : FL.P) : p (OrbitLattice.reduce i) = OrbitLattice.reduce (e i) := by
    rw [show p = _ from rfl,OrbitLattice.reduce_mulVec,Matrix.mulVecLin_apply,
      LinearMap.toMatrix'_mulVec]
    rfl
  have hi : Function.Injective p := by
    let q := ((LinearMap.toMatrix' e.symm.toLinearMap).map (Int.castRingHom (ZMod 2))).mulVecLin
    apply Function.LeftInverse.injective (g := q)
    intro i
    obtain ⟨a,rfl⟩ := OrbitLattice.reduce_surjective i
    rw [hp,show q = _ from rfl,OrbitLattice.reduce_mulVec,Matrix.mulVecLin_apply,
      LinearMap.toMatrix'_mulVec,LinearEquiv.coe_coe,e.symm_apply_apply]
  have hs : ∀ v ∈ (diffMod2 u).range, p v ∈ (diffMod2 w).range := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨a,rfl⟩ := OrbitLattice.reduce_surjective v
    exact ⟨OrbitLattice.reduce (e a),by
      rw [diffMod2_reduce,diffMod2_reduce,hp,map_sub,h]⟩
  exact LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective (p.restrict hs) from fun _ _ he =>
      Subtype.ext (hi (congrArg Subtype.val he)))

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K M] in
theorem conjugate_defect (h : RootPosition d ι dL e w) : f_w dL.w₀ = f_w w := by
  have h₁ := conjugate_bounds h.longest
  have h₂ := conjugate_bounds (u := w) (w := dL.w₀) (e := e.symm)
    (by intro a; apply e.injective; rw [h.longest,e.apply_symm_apply,e.apply_symm_apply])
  rw [f_w,f_w,le_antisymm h₁.1 h₂.1,le_antisymm h₁.2 h₂.2]

theorem open_longest (red : G.Reductive) (hn : F.Implements n d.w₀.toLinearMap) (hi : n^2 = 1) :
    OpenAt F n := by
  let : Algebra.FiniteType K G.Involutions :=
    Algebra.FiniteType.of_surjective _ (Inversion.restrict_surjective G.σ)
  obtain ⟨r⟩ := d.cascadeParameters_exist red
  obtain ⟨hr,_,ho,_⟩ := r.manuscript red
  obtain ⟨f,hf,hop⟩ := borel_orbit_open_of_detects ho.group.detects
  obtain ⟨a,rfl⟩ := Inversion.restrict_surjective G.σ f
  have h' : ¬ ∀ b ∈ F.plus, b.eval ((G.involutionAction red.smooth).orbitAt
      (involutionEval r.n hr) (Inversion.restrict G.σ a)) = 0 :=
    fun h => hf (ho.group.detects _ h)
  push Not at h'
  obtain ⟨b,hb,hb'⟩ := h'
  refine (open_lift red d (cascade_implements red r) hr ?_ hn hi).2
  apply open_translate hb (m := r.n) (n := b*r.n*b⁻¹) rfl
  refine ⟨a,?_,?_⟩
  · have he := DFunLike.congr_fun (involution_orbit_test r.n hr red.smooth b) a
    exact fun h => hb' (he.trans h)
  intro z hz hz'
  have hcon : IsConj r.n z := (isConj_iff.mpr ⟨b,rfl⟩).trans hz
  have hz₂ : z^2 = 1 := (invol_iff _).mpr (conjugate_inv ((invol_iff _).mp hr) hcon)
  obtain ⟨c,hc,hc'⟩ := hop (involutionEval z hz₂) hz'
  have he : c*r.n*c⁻¹ = z := Point.ext ((involution_orbit_test r.n hr red.smooth c).symm.trans
    (congrArg (fun u => AlgHom.comp u (Inversion.restrict G.σ)) hc'.symm))
  refine ⟨c*b⁻¹,F.plus.mul_mem hc (F.plus.inv_mem hb),?_⟩
  rw [← he]
  group

theorem longest_excess (red : G.Reductive) (hn : F.Implements n d.w₀.toLinearMap)
    (hi : n^2 = 1) : finrank K (diffOp n).ker = finrank K (subgroupLie (central n)) + f_w d.w₀ := by
  let x := psiPoint red ⟨n,hi⟩
  let := Multiplicity.group_finite red x
  have ho := open_longest red hn hi
  have hx : expPoint red x = ⟨n,hi⟩ := expPoint_psiPoint red _
  have he : atE red x = involutionEval n hi := congrArg G.involutionPoints.symm hx
  obtain ⟨_,_,hg⟩ := point_cover red d hn hi ho x (by rw [hx]) (by rw [hx]; exact ho)
  have h := hg.tangent_excess
  rw [he,central_stabilizer,tangent_stabilizer,involutionDifferential_ker] at h
  exact h

end PhaseTwo.ManuscriptOrbit
