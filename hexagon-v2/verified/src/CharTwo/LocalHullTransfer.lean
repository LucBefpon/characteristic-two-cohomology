import CharTwo.LocalHullStabilizer
import CharTwo.LocalPerpGroup

/-!
# Transferring subgroups along the hull immersion

The immersion identifies the topology on rational points with the
induced topology and takes solvable connected subgroups to solvable
connected subgroups. Its differential preserves all adjoint actions.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {D : AffineGroup K B}

theorem Hom.adjoint_map (f : D.Hom G) (x : D.Point K) (v : D.lie) :
    f.tangent (localAd x v) = localAd (f.point x) (f.tangent v) := by
  have he (a : A) : (conjugate x⁻¹).pull (f.pull a) =
      f.pull ((conjugate (f.point x)⁻¹).pull a) := by
    change (f.point ((conjugate x⁻¹).point D.generic)).eval a =
      ((conjugate (f.point x)⁻¹).point (f.point D.generic)).eval a
    have hb : f.point (base B x) = base B (f.point x) := rfl
    rw [conjugate_point,conjugate_point,base_inv,base_inv,map_mul,map_mul,map_inv,map_inv,hb]
  apply Subtype.ext
  apply Dual.ext
  intro a
  rw [localAd,localAd,tangent_apply,tangent_apply,tangent_apply,tangent_apply,he]

namespace Hull
variable (H : Subgroup (G.Point K))

abbrev embed : (scheme H).Point K →* G.Point K := (incl H).point
abbrev pre (J : Subgroup (G.Point K)) : Subgroup ((scheme H).Point K) := J.comap (embed H)

theorem embed_range : (embed H).range = closure H := by
  ext x
  exact points H x

theorem embed_closed : G.Closed ((embed H).range : Set (G.Point K)) := by
  rw [embed_range]
  exact closed H

theorem preimage_closed {S : Set (G.Point K)} (hs : G.Closed S) :
    (scheme H).Closed (embed H ⁻¹' S) := by
  intro x hx
  obtain ⟨f,hf,hn,he⟩ := hs (embed H x) hx
  obtain ⟨a,ha⟩ := hf.represent
  exact ⟨fun y => f (embed H y),⟨1,fun _ => π H a,fun _ => 1,fun y => by
    simp only [ha,Finset.univ_unique,Finset.sum_singleton,one_mul];rfl⟩,hn,fun _ h => he _ h⟩

theorem image_closed {S : Set ((scheme H).Point K)} (hs : (scheme H).Closed S) :
    G.Closed (embed H '' S) := by
  intro x hx
  by_cases h : x ∈ (embed H).range
  · obtain ⟨y,rfl⟩ := h
    obtain ⟨f,hf,hn,he⟩ := hs y (fun hy => hx ⟨y,hy,rfl⟩)
    obtain ⟨a,ha⟩ := hf.represent
    obtain ⟨a,rfl⟩ := onto H a
    refine ⟨fun z => z.eval a,⟨1,fun _ => a,fun _ => 1,fun _ => by simp⟩,?_,?_⟩
    · rw [ha] at hn
      exact hn
    rintro _ ⟨z,hz,rfl⟩
    exact (ha z).symm.trans (he z hz)
  obtain ⟨f,hf,hn,he⟩ := embed_closed H _ h
  refine ⟨f,hf,hn,?_⟩
  rintro _ ⟨y,_,rfl⟩
  exact he _ ⟨y,rfl⟩

theorem image_connected (S : Set ((scheme H).Point K)) :
    G.Connected (embed H '' S) ↔ (scheme H).Connected S := by
  constructor
  · intro hc
    refine ⟨Set.image_nonempty.mp hc.1,?_⟩
    intro U V hu hv h₁ h₂
    have ha : embed H '' S ⊆ embed H '' U ∪ embed H '' V := by
      rw [← Set.image_union]
      exact Set.image_mono h₁
    have hb : (embed H '' S ∩ embed H '' U) ∩ embed H '' V = ∅ := by
      rw [← Set.image_inter (point_inj H),← Set.image_inter (point_inj H),h₂,Set.image_empty]
    exact (hc.2 _ _ (image_closed H hu) (image_closed H hv) ha hb).imp
      (Set.image_subset_image_iff (point_inj H)).mp (Set.image_subset_image_iff (point_inj H)).mp
  intro hc
  refine ⟨hc.1.image _,?_⟩
  intro U V hu hv h₁ h₂
  apply Or.imp Set.image_subset_iff.mpr Set.image_subset_iff.mpr
  apply hc.2 _ _ (preimage_closed H hu) (preimage_closed H hv) (fun x hx => h₁ ⟨x,hx,rfl⟩)
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨⟨hx,hx'⟩,hx''⟩
  have he : embed H x ∈ (embed H '' S ∩ U) ∩ V := ⟨⟨⟨_,hx,rfl⟩,hx'⟩,hx''⟩
  exact Set.notMem_empty _ (h₂ ▸ he)

theorem map_pre {J : Subgroup (G.Point K)} (hj : J ≤ H) : (pre H J).map (embed H) = J :=
  Subgroup.map_comap_eq_self (hj.trans (by rw [embed_range];exact le H))

theorem solvable_iff (J : Subgroup ((scheme H).Point K)) :
    G.SolvableConnected (J.map (embed H)) ↔ (scheme H).SolvableConnected J := by
  let e := J.equivMapOfInjective (embed H) (point_inj H)
  constructor
  · rintro ⟨hc,hk,hs⟩
    refine ⟨?_,(image_connected H _).mp hk,Group.isSolvable_of_isSolvable_injective
      (f := e.toMonoidHom) e.injective⟩
    have he := preimage_closed H hc
    change (scheme H).Closed ((J.map (embed H)).comap (embed H) : Set ((scheme H).Point K)) at he
    rwa [Subgroup.comap_map_eq_self_of_injective (point_inj H)] at he
  rintro ⟨hc,hk,hs⟩
  exact ⟨image_closed H hc,(image_connected H _).mpr hk,
    Group.isSolvable_of_isSolvable_injective (f := e.symm.toMonoidHom) e.symm.injective⟩

theorem tangent_iff (J : Subgroup ((scheme H).Point K)) (v : (scheme H).lie) :
    (incl H).tangent v ∈ subgroupLie (J.map (embed H)) ↔ v ∈ subgroupLie J := by
  constructor
  · intro hv a ha
    obtain ⟨a,rfl⟩ := onto H a
    apply hv a
    rintro _ ⟨x,hx,rfl⟩
    exact ha x hx
  intro hv a ha
  exact hv (π H a) fun x hx => ha _ ⟨x,hx,rfl⟩

end Hull
end
end CharTwo.AffineGroup
