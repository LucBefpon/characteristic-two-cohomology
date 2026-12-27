import CharTwo.ScalarGroup
import Mathlib.RingTheory.FiniteStability

/-!
# The geometric topology is unchanged by restriction of points

Over any further field, composing a regular function with either
point bijection gives a regular function. This transports closed
and connected subsets in both directions.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A B M : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    [Field M] [Algebra K M] {f g : G.Point M → M}

theorem Regular.add (hf : G.Regular f) (hg : G.Regular g) :
    G.Regular (fun x => f x + g x) := by
  obtain ⟨m,a,c,he⟩ := hf
  obtain ⟨n,b,d,he'⟩ := hg
  refine ⟨m+n,Fin.append a b,Fin.append c d,fun x => ?_⟩
  simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,he,he']

theorem Regular.sum {ι : Type} (s : Finset ι) (f : ι → G.Point M → M)
    (h : ∀ i, G.Regular (f i)) : G.Regular (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,fun _ => 0,fun _ => 0,fun _ => by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

variable (L : Type) [Field L] [Algebra K L] [Algebra L M] [IsScalarTower K L M]

theorem Regular.restrictPoint (hf : G.Regular f) :
    (G.extendField L).Regular (fun x => f (G.restrictPoint L M x)) := by
  obtain ⟨n,a,c,he⟩ := hf
  exact ⟨n,fun i => (1 : L) ⊗ₜ[K] a i,c,fun x => he _⟩

theorem regular_scaled_tensor (G : AffineGroup K A) (c : M) (u : L ⊗[K] A) :
    G.Regular (fun x => c * ((G.restrictPoint L M).symm x).eval u) := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv =>
    simp only [map_add,mul_add]
    exact hu.add hv
  | tmul l a =>
    exact ⟨1,fun _ => a,fun _ => c * algebraMap L M l,fun x => by
      simp only [G.restrictPoint_symm_eval,Finset.univ_unique,Finset.sum_singleton,mul_assoc]⟩

theorem Regular.restrictPoint_symm {f : (G.extendField L).Point M → M}
    (hf : (G.extendField L).Regular f) :
    G.Regular (fun x => f ((G.restrictPoint L M).symm x)) := by
  obtain ⟨n,a,c,he⟩ := hf
  simp only [he]
  exact Regular.sum _ (fun i x => c i * ((G.restrictPoint L M).symm x).eval (a i))
    (fun i => regular_scaled_tensor L G _ _)

theorem Closed.restrictPoint {Z : Set (G.Point M)} (h : G.Closed Z) :
    (G.extendField L).Closed (G.restrictPoint L M ⁻¹' Z) := by
  intro x hx
  obtain ⟨f,hf,hx',he⟩ := h (G.restrictPoint L M x) hx
  exact ⟨_,hf.restrictPoint L,hx',fun _ hy => he _ hy⟩

theorem Closed.restrictPoint_symm {Z : Set ((G.extendField L).Point M)}
    (h : (G.extendField L).Closed Z) : G.Closed ((G.restrictPoint L M).symm ⁻¹' Z) := by
  intro x hx
  obtain ⟨f,hf,hx',he⟩ := h ((G.restrictPoint L M).symm x) hx
  exact ⟨_,hf.restrictPoint_symm L,hx',fun _ hy => he _ hy⟩

theorem Closed.restrictPoint_image {Z : Set ((G.extendField L).Point M)}
    (h : (G.extendField L).Closed Z) : G.Closed (G.restrictPoint L M '' Z) := by
  have he : G.restrictPoint L M '' Z = (G.restrictPoint L M).symm ⁻¹' Z := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rwa [Set.mem_preimage,MulEquiv.symm_apply_apply]
    exact fun hx => ⟨_,hx,MulEquiv.apply_symm_apply _ _⟩
  rw [he]
  exact h.restrictPoint_symm L

omit [Algebra K L] [IsScalarTower K L M] in
theorem Connected.transport [CommRing B] [Algebra L B] {J : AffineGroup L B}
    {Z : Set (G.Point M)} (h : G.Connected Z) (p : G.Point M → J.Point M)
    (hc : ∀ U, J.Closed U → G.Closed (p ⁻¹' U)) : J.Connected (p '' Z) := by
  refine ⟨h.1.image _,fun U V hu hv h₁ h₂ => ?_⟩
  have hh := h.2 _ _ (hc U hu) (hc V hv)
  refine (hh (fun _ hx => h₁ ⟨_,hx,rfl⟩) ?_).imp Set.image_subset_iff.mpr Set.image_subset_iff.mpr
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨⟨hx,hU⟩,hV⟩
  have hm : p x ∈ ((p '' Z) ∩ U) ∩ V := ⟨⟨⟨_,hx,rfl⟩,hU⟩,hV⟩
  exact Set.notMem_empty _ (h₂ ▸ hm)

theorem Connected.restrictPoint_image {Z : Set ((G.extendField L).Point M)}
    (h : (G.extendField L).Connected Z) : G.Connected (G.restrictPoint L M '' Z) :=
  h.transport K _ fun _ hc => hc.restrictPoint L

theorem Connected.restrictPoint_symm_image {Z : Set (G.Point M)} (h : G.Connected Z) :
    (G.extendField L).Connected ((G.restrictPoint L M).symm '' Z) :=
  h.transport L _ fun _ hc => hc.restrictPoint_symm L

end
end CharTwo.AffineGroup
