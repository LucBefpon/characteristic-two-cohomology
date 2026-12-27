import PhaseTwo.ManuscriptTableSpWeights

/-! # §9, actual generating sets for the three face monoids -/
namespace PhaseTwo.ManuscriptTable
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.WeylInvolutions
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {w : F.P ≃ₗ[ℤ] F.P} {a : F.P}

namespace Sp

namespace Based
variable (B : Based d)

open CharTwo.Extension.FaceData

variable [Infinite K] (h : d.RootSupport) (hw : ∀ i, d.w₀ i = -i)
include h hw

theorem long_generators : face d {B.β} = AddSubmonoid.closure ({B.ω₁} : Set F.P) := by
  ext x
  rw [B.face_iff h hw (Finset.singleton_subset_iff.mpr B.simple_β),
    AddSubmonoid.mem_closure_singleton]
  constructor
  · rintro ⟨u,v,rfl,_,hv⟩
    exact ⟨u,by rw [hv (Finset.mem_singleton_self _),weight,zero_smul,add_zero]⟩
  rintro ⟨u,rfl⟩
  exact ⟨u,0,by rw [weight,zero_smul,add_zero],
    fun he => (B.α_ne_β (Finset.mem_singleton.mp he)).elim,fun _ => rfl⟩

theorem short_generators : face d {B.α} = AddSubmonoid.closure ({B.ω₂} : Set F.P) := by
  ext x
  rw [B.face_iff h hw (Finset.singleton_subset_iff.mpr B.simple_α),
    AddSubmonoid.mem_closure_singleton]
  constructor
  · rintro ⟨u,v,rfl,hu,_⟩
    exact ⟨v,by rw [hu (Finset.mem_singleton_self _),weight,zero_smul,zero_add]⟩
  rintro ⟨v,rfl⟩
  exact ⟨0,v,by rw [weight,zero_smul,zero_add],fun _ => rfl,
    fun he => (B.α_ne_β (Finset.mem_singleton.mp he).symm).elim⟩

theorem full_generators : face d ∅ = AddSubmonoid.closure ({B.ω₁,B.ω₂} : Set F.P) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨u,v,rfl,_,_⟩ := (B.face_iff h hw (Finset.empty_subset _) x).mp hx
    exact AddSubmonoid.add_mem _
      (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_insert _ _)) u)
      (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))) v)
  apply AddSubmonoid.closure_le.mpr
  intro x hx
  apply (B.face_iff h hw (Finset.empty_subset _) x).mpr
  rcases hx with rfl|hx
  · exact ⟨1,0,by simp [weight],by simp⟩
  exact ⟨0,1,by simp [weight,Set.mem_singleton_iff.mp hx],by simp⟩

end Based

end Sp

end
end PhaseTwo.ManuscriptTable
