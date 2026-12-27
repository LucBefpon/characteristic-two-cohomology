import CharTwo.LocalHullOperations

/-!
# Generating connected subgroups

The proof only uses inverse images of closed sets under translations.
It also works for generating families whose union has not been
assumed to be closed.
-/
namespace CharTwo.AffineGroup.Hull
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {H J : Subgroup (G.Point K)} {S V : Set (G.Point K)}

theorem closed_pull (hV : G.Closed V) (p : G.Point A) :
    G.Closed ((fun g : G.Point K => Point.extend g.eval p) ⁻¹' V) := by
  intro x hx
  obtain ⟨f,hf,hn,he⟩ := hV _ hx
  obtain ⟨a,ha⟩ := hf.represent
  refine ⟨fun g => f (Point.extend g.eval p),⟨1,fun _ => p.eval a,fun _ => 1,fun g => ?_⟩,hn,
    fun _ h => he _ h⟩
  simp only [ha,Point.extend_eval,Finset.univ_unique,Finset.sum_singleton,one_mul]

theorem connected_image (hS : G.Connected S) (p : G.Point A) :
    G.Connected ((fun x : G.Point K => Point.extend x.eval p) '' S) := by
  refine ⟨hS.1.image _,?_⟩
  intro U V hu hv hc hd
  apply Or.imp Set.image_subset_iff.mpr Set.image_subset_iff.mpr
  apply hS.2 _ _ (closed_pull hu p) (closed_pull hv p) (fun x hx => hc ⟨x,hx,rfl⟩)
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨⟨hx,hx'⟩,hx''⟩
  have he : Point.extend x.eval p ∈ ((fun y : G.Point K => Point.extend y.eval p) '' S) ∩ U ∩ V :=
    ⟨⟨⟨_,hx,rfl⟩,hx'⟩,hx''⟩
  exact Set.notMem_empty _ (hd ▸ he)

theorem closed_translate (hV : G.Closed V) (x : G.Point K) :
    G.Closed ((fun g => x*g) ⁻¹' V) := by
  have h (y : G.Point K) : Point.extend y.eval (base A x * G.generic) = x*y := by
    rw [map_mul,extend_generic,extend_base]
    rfl
  simpa only [h] using closed_pull hV (base A x * G.generic)

theorem connected_generate (h : ∀ g ∈ S, ∃ Y : Set (G.Point K), G.Connected Y ∧
    1 ∈ Y ∧ g ∈ Y ∧ Y ⊆ Subgroup.closure S) :
    G.Connected (Subgroup.closure S : Set (G.Point K)) := by
  let J := Subgroup.closure S
  refine ⟨⟨1,J.one_mem⟩,?_⟩
  intro U V hu hv hc hd
  have side (x : G.Point K) (hx : x ∈ J) : x ∈ U ↔ x ∉ V := by
    refine ⟨fun h₁ h₂ => ?_,fun h₂ => (hc hx).resolve_right h₂⟩
    have he : x ∈ (J : Set (G.Point K)) ∩ U ∩ V := ⟨⟨hx,h₁⟩,h₂⟩
    exact Set.notMem_empty _ (hd ▸ he)
  have stable (g : G.Point K) (hg : g ∈ J) : ∀ x ∈ J, x ∈ U ↔ x*g ∈ U := by
    induction hg using Subgroup.closure_induction with
    | one => exact fun x _ => by rw [mul_one]
    | mul g f hg _ ih ig =>
      intro x hx
      rw [← mul_assoc,← ig _ (J.mul_mem hx hg),ih x hx]
    | inv g hg ih =>
      intro x hx
      have hh := ih _ (J.mul_mem hx (J.inv_mem hg))
      rw [inv_mul_cancel_right] at hh
      exact hh.symm
    | mem g hg =>
      intro x hx
      obtain ⟨Y,hy,h₁,hg',hs⟩ := h _ hg
      have ha := hy.2 _ _ (closed_translate hu x) (closed_translate hv x)
        (fun _ ht => hc (J.mul_mem hx (hs ht)))
      have he : (Y ∩ (fun a => x*a) ⁻¹' U) ∩ (fun a => x*a) ⁻¹' V = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro a ⟨⟨ha,ha'⟩,ha''⟩
        exact (side _ (J.mul_mem hx (hs ha))).mp ha' ha''
      rcases ha he with hu'|hv'
      · exact iff_of_true (by simpa using (show x*1 ∈ U from hu' h₁)) (hu' hg')
      · rw [side _ hx,side _ (J.mul_mem hx (Subgroup.subset_closure hg))]
        exact iff_of_false (not_not.mpr (by simpa using (show x*1 ∈ V from hv' h₁)))
          (not_not.mpr (hv' hg'))
  have he (x : G.Point K) (hx : x ∈ J) : 1 ∈ U ↔ x ∈ U := by
    simpa only [one_mul] using stable x hx 1 J.one_mem
  by_cases h1 : (1 : G.Point K) ∈ U
  · exact Or.inl (fun x hx => (he x hx).mp h1)
  exact Or.inr fun x hx => (hc hx).resolve_left (mt (he x hx).mpr h1)

theorem connected_closure (h : G.Connected S) (h₁ : 1 ∈ S) :
    G.Connected (Subgroup.closure S : Set (G.Point K)) :=
  connected_generate fun _ hx => ⟨S,h,h₁,hx,Subgroup.subset_closure⟩

theorem connected_sup (h : G.Connected (H : Set (G.Point K))) (j : G.Connected (J : Set (G.Point K))) :
    G.Connected ((H ⊔ J : Subgroup (G.Point K)) : Set (G.Point K)) := by
  have he : Subgroup.closure ((H : Set (G.Point K)) ∪ J) = H ⊔ J := by
    rw [Subgroup.closure_union,Subgroup.closure_eq,Subgroup.closure_eq]
  rw [← he]
  apply connected_generate
  intro x hx
  rw [he]
  rcases hx with hx|hx
  · exact ⟨_,h,H.one_mem,hx,show H ≤ H ⊔ J from le_sup_left⟩
  exact ⟨_,j,J.one_mem,hx,show J ≤ H ⊔ J from le_sup_right⟩

end
end CharTwo.AffineGroup.Hull
