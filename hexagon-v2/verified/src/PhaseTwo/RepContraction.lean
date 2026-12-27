import PhaseTwo.RepStabilizer

/-!
# Contracting the unipotent part of the Borel stabilizer

If a normalizing involution fixes a positive unipotent, then the
unipotent contracts under the sum of twice rho and its transform.
This cocharacter centralizes the involution, so the resulting curve
lies in the reduced Borel stabilizer.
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


open Polynomial

variable {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} {u : G.Point K}

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem flow_connected {r : ℕ} (T : G.Torus r) {μ : CharTwo.Lattice r} (hu : u ∈ T.rising μ) :
    G.Connected (insert 1 (Set.range fun z : Kˣ => T.flow μ z u)) := by
  apply Hull.connected_test _ (Set.insert_nonempty _ _)
  intro a b hab
  obtain ⟨p,hp,hp'⟩ := (show T.Collapses μ u from hu) a
  obtain ⟨q,hq,hq'⟩ := (show T.Collapses μ u from hu) b
  have hpq : p * q = 0 := by
    apply poly_units_ext
    intro z
    rw [eval_mul,hp',hq',eval_zero,hab _ (Set.mem_insert_of_mem _ ⟨z,rfl⟩)]
  rcases mul_eq_zero.mp hpq with h|h
  · left
    rintro _ (rfl|⟨z,rfl⟩)
    · rw [Point.one_eval,Algebra.algebraMap_self_apply,← hp,h,eval_zero]
    rw [← hp',h,eval_zero]
  right
  rintro _ (rfl|⟨z,rfl⟩)
  · rw [Point.one_eval,Algebra.algebraMap_self_apply,← hq,h,eval_zero]
  rw [← hq',h,eval_zero]

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem face_centralizes (d : F.Data) (hn : F.Implements n w.toLinearMap)
    (hi : w.symm = w) (z : Kˣ) :
    F.T.τ (cocharacter (face d w) z) ∈ Subgroup.centralizer ({n} : Set (G.Point K)) := by
  obtain ⟨v,hv,he⟩ := hn (cocharacter (face d w) z)
  have h : v = cocharacter (face d w) z := by
    apply Lattice.character_separates_points
    intro i
    rw [← he,LinearEquiv.coe_coe,character_pair,character_pair,face_fixed d hi]
  exact fixed_iff.mpr (hv.trans (congrArg F.T.τ h))

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem face_contracts (d : F.Data) (hn : F.Implements n w.toLinearMap)
    (hu : u ∈ F.T.rising d.twiceRho)
    (hc : u ∈ Subgroup.centralizer ({n} : Set (G.Point K))) :
    u ∈ F.T.rising (face d w) := by
  apply F.T.rising_test.mpr
  intro i a ha he
  rw [face_apply,height,height] at he
  by_cases h : 0 ≤ Lattice.pair i d.twiceRho
  · exact F.T.rising_test.mp hu i a ha h
  have hw : G.diagonal n a ∈ F.T.testWeights.eig G.diagonal (w i) :=
    hn.weight (d := d) (π := G.diagonal) (i := i) ha
  have hz := F.T.rising_test.mp hu _ _ hw (by omega)
  rwa [G.diagonal_apply,← Hom.point_eval,conjugate_at,fixed_iff.mp hc,Hom.counit] at hz

theorem unipotent_in_component (red : G.Reductive) (d : F.Data)
    (hn : F.Implements n w.toLinearMap) (hi : w.symm = w)
    (hu : u ∈ F.U) (hc : u ∈ Subgroup.centralizer ({n} : Set (G.Point K))) :
    u ∈ neutral (Subgroup.centralizer ({n} : Set (G.Point K)) ⊓ F.plus) := by
  have hu' : u ∈ F.T.rising d.twiceRho := by
    rw [← SetLike.mem_coe,← (d.radicals red).1]
    exact hu
  let J := Subgroup.centralizer ({n} : Set (G.Point K)) ⊓ F.plus
  have h := flow_connected F.T (face_contracts d hn hu' hc)
  have hr : u ∈ Set.range (fun z : Kˣ => F.T.flow (face d w) z u) :=
    ⟨1,F.T.flow_one _ _⟩
  apply subset_neutral _ h (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hr)
  rintro _ (rfl|⟨z,rfl⟩)
  · exact J.one_mem
  change F.T.flow (face d w) z u ∈ J
  rw [F.T.flow_eq]
  have ht : F.T.τ (cocharacter (face d w) z) ∈ J :=
    ⟨face_centralizes d hn hi z,F.torus_plus ⟨_,rfl⟩⟩
  exact J.mul_mem (J.mul_mem ht ⟨hc,hu.1⟩) (J.inv_mem ht)


end PhaseTwo.Rep
