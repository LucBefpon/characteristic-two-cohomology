import PhaseTwo.RepFixedTorus

/-!
# An auxiliary chamber for a fixed cocharacter

Choose a cocharacter fixed by the involution whose vanishing roots
are precisely the negated ones. Refining the weak order associated to it
gives a chamber in which it is dominant. The normalizer can thus be
placed in the connected moving Levi without changing the original point.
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


omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem fixed_direction (d : F.Data) {w : F.P ≃ₗ[ℤ] F.P} (hi : w.symm = w) :
    ∃ μ : F.Y, Preserves w μ ∧ OppositeOn d μ w := by
  let S := insert 0 (d.signedRoots.image (fun a => a + w a))
  obtain ⟨η,hη⟩ := Lattice.separates S
  let μ := η + Lattice.dualMap w.toLinearMap η
  have hp (a : F.P) : Lattice.pair a μ = Lattice.pair (a + w a) η := by
    dsimp only [μ]
    rw [pair_add,dual_pair,add_pair]
    rfl
  refine ⟨μ,fun a => ?_,fun a ha hz => ?_⟩
  · have h := w.symm_apply_apply a
    rw [hi] at h
    rw [hp,hp,h,add_comm]
  rw [hp] at hz
  have he : a + w a = 0 := hη
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun i => i + w i) ha))
    (Finset.mem_insert_self _ _) (hz.trans (zero_pair _).symm)
  exact eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans he)

theorem normalized_moving (red : G.Reductive) (d : F.Data)
    {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s} (hs : Function.Surjective π)
    {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P} (hn : F.Implements n w.toLinearMap)
    (hi : w.symm = w) (hπ : ∀ a : F.P, π a = 0 ↔ w a = -a) :
    n ∈ (subtorus F.T hs).central ⊤ := by
  classical
  let := red.domain
  obtain ⟨μ,hw,ho⟩ := fixed_direction d hi
  let U := insert 0 d.signedRoots
  obtain ⟨θ,hθ,hlt⟩ := refine_order μ U
  have h₀ : (0 : F.P) ∈ U := Finset.mem_insert_self _ _
  have hr : F.T.RegularLine θ := by
    intro a ha v hv hw' he
    exact ha (hθ (Finset.mem_insert_of_mem ((d.signed_roots red a).mpr ⟨ha,v,hv,hw'⟩))
      h₀ (he.trans (zero_pair θ).symm))
  obtain ⟨P,N,hP,hN,hPN,hpos⟩ := inherited_chamber red F.T F.maximal hr
  let J : G.Flag := ⟨F.rank,F.T,F.maximal,P,N,hP,hN,hPN⟩
  obtain ⟨b⟩ := J.data_exists red
  have hsub (a : F.P) (ha : a ∈ b.roots) : a ∈ d.signedRoots := by
    obtain ⟨hi,v,_,hv,hv'⟩ := (b.positive _).mp ha
    exact (d.signed_roots red a).mpr ⟨hi,v,hv,hv'⟩
  have hd : DominantCochar b μ := by
    intro a ha
    obtain ⟨hi,v,hv,hne,hv'⟩ := (b.positive _).mp ha
    have h := hpos _ hi _ hv hne hv'
    by_contra! hneg
    have h' := hlt a (Finset.mem_insert_of_mem (hsub a ha)) _ h₀
      (by rw [zero_pair]; exact hneg)
    rw [zero_pair] at h'
    exact (not_lt_of_ge h.le) h'
  apply normalizer_in red hd _ (torus_subcentral F.T hs) _ hn hw
  obtain ⟨rank,hd'⟩ := root_structure K G red J b
  intro a ha he
  let q := (rank.rootGroups hd').root a ha
  exact ⟨q,reflection_subcentral (F := J) (d := b) hs ((hπ a).mpr (ho a (hsub a ha) he)) q⟩


end PhaseTwo.Rep
