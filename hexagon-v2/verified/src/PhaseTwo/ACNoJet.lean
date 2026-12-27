import PhaseTwo.ACHexagon

/-! # A weight gap forces a zero differential -/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge


variable {μ : F.P} {u : A}

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem SectionWeight.ad (h : SectionWeight d lam μ u) (sep : G.separating)
    (t : TorusPoints K F.rank) :
    (AffineGroup.conjugate (F.T.τ t)⁻¹).pull u = (character (lam-μ) t : K) • u := by
  apply sep
  intro g
  rw [localAd_pull,map_smul,smul_eq_mul]
  exact d.inducedSpace_value h.section_mem h.eig t g

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem SectionWeight.tangent (h : SectionWeight d lam μ u) (sep : G.separating)
    {v : G.lie} (hv : F.T.Weight a v) (hne : v.val.lin u ≠ 0) : a = lam-μ := by
  by_contra ha
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := d.weights.separate ha
  change F.T.χ a (F.T.τ t) ≠ F.T.χ (lam-μ) (F.T.τ t) at ht
  rw [F.T.χ_apply,F.T.χ_apply] at ht
  apply ht
  apply mul_right_cancel₀ hne
  have he := congrArg (fun x : G.lie => x.val.lin u) (hv t)
  change (localAd (F.T.τ t) v).val.lin u = (character a t : K) * v.val.lin u at he
  rw [localAd,Hom.tangent_apply,h.ad sep,map_smul,smul_eq_mul] at he
  exact he.symm

theorem SectionWeight.no_jet (h : SectionWeight d lam (-lam) u)
    (red : G.Reductive) (hl : lam ∈ d.roots) (v : G.lie) : v.val.lin u = 0 := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  change v ∈ LinearMap.ker (G.jetCovector u)
  apply d.weightProj_induction
  intro a
  rw [LinearMap.mem_ker,jetCovector_apply]
  by_contra he
  have hwt := h.tangent (G.separating_of_smooth red.smooth) (d.weightProj_weight a v) he
  rw [sub_neg_eq_add] at hwt
  subst a
  have hh : 0 < d.height (lam+lam) := by
    have he := rank.support.positive _ hl
    rw [height,add_pair]
    exact add_pos he he
  have hn : lam+lam ≠ 0 := fun hz => by rw [hz,d.height_zero] at hh; exact (lt_irrefl _ hh)
  have hv : d.weightProj (lam+lam) v ≠ 0 := by
    intro hz
    rw [hz] at he
    exact he rfl
  rcases rank.support _ hn _ hv (d.weightProj_weight _ v) with hp | hm
  · exact hd _ hl hp
  have hh' := rank.support.positive _ hm
  rw [height,neg_pair] at hh'
  rw [height] at hh
  omega

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem square_velocity (v : G.lie) (z : A) : v.val.lin (z^2) = 0 := by
  rw [pow_two,v.property z z,CharTwo.add_self_eq_zero]

theorem translated_square (red : G.Reductive) (h : ∀ v : G.lie, v.val.lin u = 0)
    (ht : ∀ g : G.Point K, ∃ z, G.regularL g⁻¹ u = u + z^2) : ∃ w : A, w^2 = u := by
  have sep := G.separating_of_smooth red.smooth
  apply (mem_squares_iff (K := K) u).mp
  apply smooth_square sep red.smooth
  intro v
  apply sep
  intro g
  obtain ⟨z,hz⟩ := ht g
  rw [← G.regular_apply,Cartier.value sep,hz,map_add,h v,square_velocity,zero_add,map_zero]

end
end CharTwo.PhaseTwo.AC
