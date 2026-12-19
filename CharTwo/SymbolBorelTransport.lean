import CharTwo.SymbolRelativeDensity

/-!
# Transport of connected solvable subgroups

Pullback by a group automorphism preserves the pointwise notion of
closed connected solvable subgroup used to define the flag. The
tangent subspace of a subgroup is stable under its adjoint action.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {B : Subgroup (G.Point K)} {S : Set (G.Point K)}

theorem Closed.pull (h : G.Closed S) (f : G.Hom G) :
    G.Closed ((fun x : G.Point K => f.point x) ⁻¹' S) := by
  intro g hg
  obtain ⟨u,hu,hn,he⟩ := h _ hg
  obtain ⟨a,ha⟩ := hu.represent
  refine ⟨fun x => u (f.point x),⟨1,fun _ => f.pull a,fun _ => 1,fun x => ?_⟩,hn,
    fun _ h' => he _ h'⟩
  simp only [ha,Hom.point_eval,Finset.univ_unique,Finset.sum_singleton,one_mul]

theorem Connected.image (h : G.Connected S) (f : G.Hom G) :
    G.Connected ((fun x : G.Point K => f.point x) '' S) := by
  refine ⟨h.1.image _,fun U V hu hv h1 h2 => ?_⟩
  have he := h.2 _ _ (hu.pull f) (hv.pull f)
  have hc : S ⊆ (fun x : G.Point K => f.point x) ⁻¹' U ∪
      (fun x : G.Point K => f.point x) ⁻¹' V :=
    fun x hx => h1 ⟨x,hx,rfl⟩
  refine (he hc ?_).imp Set.image_subset_iff.mpr Set.image_subset_iff.mpr
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨⟨hx,hu'⟩,hv'⟩
  have hm : f.point x ∈ ((fun y : G.Point K => f.point y) '' S ∩ U) ∩ V :=
    ⟨⟨⟨_,hx,rfl⟩,hu'⟩,hv'⟩
  exact Set.notMem_empty _ (h2 ▸ hm)

theorem SolvableConnected.preimage (h : G.SolvableConnected B) (f g : G.Hom G)
    (hl : Function.LeftInverse (fun x : G.Point K => g.point x) (fun x => f.point x))
    (hr : Function.RightInverse (fun x : G.Point K => g.point x) (fun x => f.point x)) :
    G.SolvableConnected (B.comap f.point) := by
  refine ⟨h.1.pull f,?_,?_⟩
  · have he : (B.comap f.point : Set (G.Point K)) =
        (fun x : G.Point K => g.point x) '' (B : Set (G.Point K)) := by
      ext x
      constructor
      · exact fun hx => ⟨f.point x,hx,hl x⟩
      · rintro ⟨x,hx,rfl⟩
        change f.point (g.point x) ∈ B
        rwa [show f.point (g.point x) = x from hr x]
    rw [he]
    exact h.2.1.image g
  · let _ : Group.IsSolvable B := h.2.2
    apply Group.isSolvable_of_isSolvable_injective (f := f.point.subgroupComap B)
    exact fun x y hxy => Subtype.ext (hl.injective (congrArg Subtype.val hxy))

theorem conjugate_at (g x : G.Point K) : (conjugate g).point x = g⁻¹*x*g :=
  conjugate_point g x

theorem SolvableConnected.conjugated (h : G.SolvableConnected B) (g : G.Point K) :
    G.SolvableConnected (B.comap (conjugate g).point) := by
  apply h.preimage _ (conjugate g⁻¹)
  · intro x
    simp only [conjugate_at,inv_inv,mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one]
  · intro x
    simp only [conjugate_at,inv_inv,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]

theorem subgroupLie_ad {x : G.lie} (hx : x ∈ subgroupLie B)
    {g : G.Point K} (hg : g ∈ B) : localAd g x ∈ subgroupLie B := by
  intro a ha
  rw [localAd,Hom.tangent_apply]
  apply hx
  intro u hu
  rw [← Hom.point_eval,conjugate_at,inv_inv]
  exact ha _ (B.mul_mem (B.mul_mem hg hu) (B.inv_mem hg))

end
end CharTwo.AffineGroup
