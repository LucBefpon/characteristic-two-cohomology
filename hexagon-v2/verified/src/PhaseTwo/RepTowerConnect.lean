import PhaseTwo.IntervalBasis

/-!
# Connected subsets and central isogenies containing all squares
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Residual _root_.PhaseTwo.Interval
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C E : Type} [Field K] [CommRing A] [CommRing B] [CommRing C] [CommRing E]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K E]
    {G : AffineGroup K A} {Q : AffineGroup K B} {N : AffineGroup K C} {M : AffineGroup K E}
    {r s t : ℕ}

theorem connected_by_square {S : Set (G.Point K)} (h : G.Connected S)
    (f : G.Point K → Q.Point K)
    (hf : ∀ b : B, ∃ a : A, ∀ x, (f x).eval b ^ 2 = x.eval a) :
    Q.Connected (f '' S) := by
  have hp (Z : Set (Q.Point K)) (hc : Q.Closed Z) : G.Closed (f ⁻¹' Z) := by
    apply closed_of_test
    intro x hx
    apply hc.test
    intro b hb
    obtain ⟨a,ha⟩ := hf b
    apply sq_eq_zero_iff.mp
    rw [ha]
    apply hx
    intro y hy
    rw [← ha,hb _ hy,zero_pow (by decide : 2 ≠ 0)]
  refine ⟨h.1.image _,fun U V hu hv hcov hdisj => ?_⟩
  have hc : S ⊆ f ⁻¹' U ∪ f ⁻¹' V := fun x hx => hcov ⟨x,hx,rfl⟩
  refine (h.2 _ _ (hp _ hu) (hp _ hv) hc ?_).imp
    Set.image_subset_iff.mpr Set.image_subset_iff.mpr
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨⟨hx,hU⟩,hV⟩
  have hm : f x ∈ (f '' S ∩ U) ∩ V := ⟨⟨⟨x,hx,rfl⟩,hU⟩,hV⟩
  exact Set.notMem_empty _ (hdisj ▸ hm)

theorem connected_push {S : Set (G.Point K)} (h : G.Connected S)
    (f : G.Hom Q) : Q.Connected (f.point '' S) := by
  apply connected_by_square h
  exact fun b => ⟨f.pull b ^ 2,fun x => by rw [Hom.point_eval,map_pow]⟩

theorem connected_square_lift {S : Set (Q.Point K)} (h : Q.Connected S)
    {f : G.Hom Q} (hf : Function.Bijective (f.point (R := K)))
    (hs : Local.Squares f.pull.toRingHom) : G.Connected (f.point ⁻¹' S) := by
  let g := Equiv.ofBijective _ hf
  have he : f.point ⁻¹' S = g.symm '' S := by
    ext x
    exact ⟨fun hx => ⟨g x,hx,g.symm_apply_apply _⟩,
      by rintro ⟨y,hy,rfl⟩; change g (g.symm y) ∈ S; rwa [g.apply_symm_apply]⟩
  rw [he]
  apply connected_by_square h
  intro a
  obtain ⟨b,hb⟩ := hs a
  change f.pull b = _ at hb
  refine ⟨b,fun y => ?_⟩
  rw [← map_pow,← hb,← Hom.point_eval]
  exact congrArg (fun x : Q.Point K => x.eval b) (g.apply_symm_apply y)


end PhaseTwo.Rep
