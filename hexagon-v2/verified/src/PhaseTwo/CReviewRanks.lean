import PhaseTwo.CReviewResidual
import PhaseTwo.SliceDimension

/-!
# Additivity of the two integer counts for both residual actions
-/

noncomputable section
namespace PhaseTwo.CReview

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Residual _root_.PhaseTwo.Interval
open _root_.PhaseTwo.Chart
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000

universe u
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {I J : Finset F.P} {w v : F.P ≃ₗ[ℤ] F.P} {n y : G.Point K} {x x₀ : Null G}
    {red : G.Reductive}


variable {B C : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
  {M : AffineGroup K B} {D : M.Flag} {dM : D.Data} {e : M.Hom G}
  {ρ : F.P →ₗ[ℤ] D.P} {hρ : Function.Surjective ρ} {m : M.Point K}
  {uM : D.P ≃ₗ[ℤ] D.P} {Q : AffineGroup K C} {V : Q.Flag} {dQ : V.Data}
  {α : M.Hom Q} {j : V.P →ₗ[ℤ] F.P} {uQ : V.P ≃ₗ[ℤ] V.P}
  {IM : Finset D.P} {IQ : Finset V.P}

open Module _root_.PhaseTwo.Slice

omit [Algebra.FiniteType K A] [CharP K 2] in
theorem anti_add_fixed (hw : F.Implements n w.toLinearMap) (hi : n⁻¹ = n) :
    r_w w + finrank ℤ (fixedLattice w) = F.rank := by
  obtain ⟨s,π,hs,h⟩ := anti_exists hw hi
  have hsq : Function.Involutive w := fun x => by
    have he := w.symm_apply_apply x
    rwa [action_involutive hw hi] at he
  have he : π.ker = fixedLattice w := by
    ext a
    rw [LinearMap.mem_ker,h.kernel,mem_fixedLattice]
  have h₁ : finrank ℤ F.P = F.rank := (finrank_pi ℤ).trans (Fintype.card_fin _)
  have h₂ : finrank ℤ (CharTwo.Lattice s) = s := (finrank_pi ℤ).trans (Fintype.card_fin _)
  have hr := π.finrank_range_add_finrank_ker
  rw [he,LinearMap.range_eq_top.mpr hs,finrank_top,h₁,h₂,anti_rank h hsq] at hr
  exact hr

omit [Algebra.FiniteType K A] [CharP K 2] [IsAlgClosed K] in
theorem fixed_rank_eq (pr : Projected d w dQ j) :
    finrank ℤ (fixedLattice w) = V.rank := by
  have he : LinearMap.range j = fixedLattice w := by
    ext a
    rw [pr.image,mem_fixedLattice]
  rw [← he,LinearMap.finrank_range_of_inj pr.injective]
  exact (finrank_pi ℤ).trans (Fintype.card_fin _)

omit [Algebra.FiniteType K A] [CharP K 2] in
theorem fixed_add_quotient (hw : F.Implements n w.toLinearMap) (hi : n⁻¹ = n)
    (p : Plus F w n hρ) (pr : Projected d w dQ j) : D.rank = V.rank := by
  have he : ρ.ker = antiFixed w := by
    ext a
    rw [LinearMap.mem_ker,p.kernel,mem_antiFixed]
  have h₁ : finrank ℤ F.P = F.rank := (finrank_pi ℤ).trans (Fintype.card_fin _)
  have h₂ : finrank ℤ D.P = D.rank := (finrank_pi ℤ).trans (Fintype.card_fin _)
  have hr := ρ.finrank_range_add_finrank_ker
  rw [he,LinearMap.range_eq_top.mpr hρ,finrank_top,h₁,h₂] at hr
  have hc := anti_add_fixed hw hi
  rw [fixed_rank_eq pr,r_w] at hc
  omega

omit [Algebra.FiniteType K A] [CharP K 2] in
theorem residual_r (hw : F.Implements n w.toLinearMap) (hi : n⁻¹ = n)
    (p : Plus F w n hρ) (pr : Projected d w dQ j)
    (lab : Matched d w v n y e α dM dQ ρ j m uM uQ) : r_w uM = r_w uQ := by
  let k := ρ.comp j
  have hk : Function.Injective k :=
    fun _ _ he => pr.injective (p.inj_fixed (pr.fixed _) (pr.fixed _) he)
  have hk' (a : V.P) : k (uQ a) = uM (k a) := by
    rw [show k = ρ.comp j from rfl,LinearMap.comp_apply,lab.projection,lab.restriction]
    rfl
  have h₁ : finrank ℤ (fixedLattice uQ) ≤ finrank ℤ (fixedLattice uM) := by
    rw [(Submodule.equivMapOfInjective k hk (fixedLattice uQ)).finrank_eq]
    apply Submodule.finrank_mono
    rintro _ ⟨a,ha,rfl⟩
    rw [mem_fixedLattice,← hk',(mem_fixedLattice _ _).mp ha]
  have h₂ : finrank ℤ (antiFixed uQ) ≤ finrank ℤ (antiFixed uM) := by
    rw [(Submodule.equivMapOfInjective k hk (antiFixed uQ)).finrank_eq]
    apply Submodule.finrank_mono
    rintro _ ⟨a,ha,rfl⟩
    rw [mem_antiFixed,← hk',(mem_antiFixed _ _).mp ha,map_neg]
  have h₃ := anti_add_fixed lab.label.imp lab.label.inv
  have h₄ := anti_add_fixed lab.quotient (by rw [← map_inv,lab.label.inv])
  have h₅ := fixed_add_quotient hw hi p pr
  change r_w uQ ≤ r_w uM at h₂
  omega

omit [Algebra.FiniteType K A] [CharP K 2] in
theorem rank_add (hw : F.Implements n w.toLinearMap) (hi : n⁻¹ = n)
    (hv : F.Implements y v.toLinearMap) (hi' : y⁻¹ = y)
    (h : WeylInvolution d w) (h' : WeylInvolution d v)
    (pr : Projected d w dQ j) (lab : Matched d w v n y e α dM dQ ρ j m uM uQ) :
    r_w w + r_w uQ = r_w v := by
  have he : (fixedLattice uQ).map j = fixedLattice v := by
    ext a
    rw [mem_fixedLattice]
    constructor
    · rintro ⟨b,hb,rfl⟩
      rw [← lab.projection,(mem_fixedLattice _ _).mp hb]
    intro ha
    obtain ⟨b,rfl⟩ := (pr.image _).mpr (nested_fixed h h' lab.nested ha)
    exact ⟨b,(mem_fixedLattice _ _).mpr (pr.injective ((lab.projection b).trans ha)),rfl⟩
  have h₁ := anti_add_fixed hw hi
  have h₂ := anti_add_fixed hv hi'
  have h₃ := anti_add_fixed lab.quotient (by rw [← map_inv,lab.label.inv])
  rw [fixed_rank_eq pr] at h₁
  rw [← he,← (Submodule.equivMapOfInjective j pr.injective (fixedLattice uQ)).finrank_eq] at h₂
  omega

omit [Algebra.FiniteType K A] [CharP K 2] [IsAlgClosed K] in
theorem residual_p (hM : dM.Signed) (hQ : dQ.Signed) (b : FixedBase d w e dM ρ)
    (p : Plus F w n hρ) (pr : Projected d w dQ j)
    (lab : Matched d w v n y e α dM dQ ρ j m uM uQ) : p_w dM uM = p_w dQ uQ := by
  let k := ρ.comp j
  have hk : Function.Injective k :=
    fun _ _ he => pr.injective (p.inj_fixed (pr.fixed _) (pr.fixed _) he)
  have hk' (a : V.P) : k (uQ a) = uM (k a) := by
    rw [show k = ρ.comp j from rfl,LinearMap.comp_apply,lab.projection,lab.restriction]
    rfl
  have ht : dQ.roots.image k = dM.roots := by
    rw [← b.positive_image,← pr.positive_image,Finset.image_image]
    rfl
  have ht' : (dQ.roots.filter (fun a => uQ a = a)).image k =
      dM.roots.filter (fun a => uM a = a) := by
    ext a
    rw [Finset.mem_image,Finset.mem_filter,← ht,Finset.mem_image]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨ha,hf⟩ := Finset.mem_filter.mp ha
      exact ⟨⟨a,ha,rfl⟩,by rw [← hk',hf]⟩
    rintro ⟨⟨a,ha,rfl⟩,hf⟩
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,hk ((hk' _).trans hf)⟩,rfl⟩
  have hN : dM.N = dQ.N := by
    change dM.roots.card = dQ.roots.card
    rw [← ht,Finset.card_image_of_injective _ hk]
  rw [p_w_eq_N_sub_fixed_pos hM,p_w_eq_N_sub_fixed_pos hQ,hN,
    ← ht',Finset.card_image_of_injective _ hk]

end PhaseTwo.CReview
end
