import PhaseTwo.ManuscriptOrbitCharacterRoot

/-!
# Centralizing the fixed torus

At a tangent vector centralizing the fixed torus, every nonzero
ambient weight component has weight negated by w. Removing the
paired root velocities leaves a toral tangent to the reduced
centralizer. The open orbit torus calculation places it in the
tangent of the fixed torus itself.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.Extension.RootWeights CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.FixedVector CharTwo.Extension.Splitting
open CharTwo.Extension.Integration CharTwo.AstraSprint.Orbit
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {n : G.Point K}
    {w : F.P ≃ₗ[ℤ] F.P} {a : A} {i : F.P} {v : G.lie}

namespace Character

variable {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s} {hs : Function.Surjective π}

theorem projection (d : F.Data) (i : F.P)
    (hv : (subtorus F.T hs).Weight 0 v) (hp : d.weightProj i v ≠ 0) : π i = 0 := by
  by_contra hz
  obtain ⟨t,ht⟩ := separate (K := K) hz
  let u := pullPoints K π t
  have h : F.Implements (F.T.τ u) (LinearEquiv.refl ℤ F.P).toLinearMap := by
    intro t
    refine ⟨t,?_,fun j => rfl⟩
    rw [← map_inv,← map_mul,← map_mul,mul_comm u⁻¹,mul_assoc,inv_mul_cancel,mul_one]
  have he : localAd (F.T.τ u) v = v := by
    have ha := hv t
    rw [subtorus_at,character_zero,Units.val_one,one_smul] at ha
    exact ha
  have hc := normalizer_projection h d i v
  rw [he,LinearEquiv.refl_apply,d.weightProj_weight i v] at hc
  unfold u at hc
  rw [character_pull] at hc
  apply ht
  rw [character_zero]
  exact Units.ext (smul_left_injective K hp (hc.symm.trans (one_smul K _).symm))

namespace Test

variable (h : Test F n a)

theorem fixed_lie (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (hπ : ∀ j : F.P, π j = 0 ↔ w j = -j)
    (hv : (subtorus F.T hs).Weight 0 v) (hc : v ∈ subgroupLie (H n)) :
    v ∈ subgroupLie (neutral h.kernel) ⊔ subgroupLie F.T.τ.range := by
  let := red.domain
  obtain ⟨r,hd⟩ := root_structure K G red F d
  have hw := weyl_of_normalizer red d hn ((invol_iff _).mp hi)
  have hn' : localAd n v = v := centralizer_ad hc (Set.mem_singleton _)
  rw [← fixed_sum r hw hn hn']
  apply Submodule.add_mem
  · exact Submodule.mem_sup_right (r.central _ (d.weightProj_weight 0 v))
  apply Submodule.add_mem
  · apply Submodule.sum_mem
    intro i hi'
    by_cases hz : d.weightProj i v = 0
    · rw [hz,map_zero]
      exact Submodule.zero_mem _
    exact h.paired r hd hn (by rwa [← sq]) (Finset.mem_filter.mp (Finset.mem_filter.mp hi').1).1
      ((hπ i).mp (projection d i hv hz)) (d.weightProj_weight i v)
  rw [Finset.sum_eq_zero]
  · exact Submodule.zero_mem _
  intro i hi'
  by_contra hz
  have hm := (hπ i).mp (projection d i hv hz)
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi'
  exact d.signedRoot_ne ⟨i,h₁⟩ (neg_eq_self.mp (hm.symm.trans h₂))

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem torus_le (he : (subtorus F.T hs).τ.range = fixed_torus F n) :
    fixed_torus F n ≤ neutral h.kernel := by
  apply subset_neutral _ _ (fixed_torus F n).one_mem
  · exact fun t ht => ⟨ht.2,h.torus t ht⟩
  rw [← he]
  exact Torus.connected_points _

theorem tangent (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) (ho : OpenAt F n)
    (hπ : ∀ j : F.P, π j = 0 ↔ w j = -j)
    (he : (subtorus F.T hs).τ.range = fixed_torus F n) :
    subgroupLie ((subtorus F.T hs).central (H n)) ≤ subgroupLie (neutral h.kernel) := by
  let T := subtorus F.T hs
  intro v hv
  have hc := lie_mono (T.central_le _) hv
  obtain ⟨u,hu,t,ht,rfl⟩ := Submodule.mem_sup.mp (h.fixed_lie red d hn hi hπ (T.central_weight hv) hc)
  have hh : t ∈ subgroupLie (H n) := by
    simpa only [add_sub_cancel_left] using (subgroupLie (H n)).sub_mem hc (lie_mono h.le hu)
  exact Submodule.add_mem _ hu (lie_mono (h.torus_le he) (toral_intersection red d hn hi ho ⟨ht,hh⟩))

end Test
end Character

end PhaseTwo.ManuscriptOrbit
