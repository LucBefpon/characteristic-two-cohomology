import CharTwo.SymbolComponent

/-!
# Solvable identity components and comparison of conjugates

No closed subset of an affine group can be conjugated strictly
inside itself. This follows from noetherianity of the coordinate
algebra and requires no dimension argument.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {B C : Subgroup (G.Point K)} {S : Set (G.Point K)} {g : G.Point K}

theorem neutral_solvable (hb : G.Closed (B : Set (G.Point K))) (sol : Group.IsSolvable B) :
    G.SolvableConnected (neutral B) := by
  refine ⟨neutral_closed hb,neutral_connected B,?_⟩
  exact Group.isSolvable_of_isSolvable_injective
    (f := Subgroup.inclusion (neutral_le B)) (Subgroup.inclusion_injective _)

theorem Borel.neutral_eq (h : G.Borel B) (hc : G.Closed (C : Set (G.Point K)))
    (sol : Group.IsSolvable C) (hle : B ≤ C) : neutral C = B :=
  h.2 _ (neutral_solvable hc sol) (subset_neutral hle h.1.2.1 B.one_mem)

theorem Borel.contains_connected (h : G.Borel B) (hc : G.Closed (C : Set (G.Point K)))
    (sol : Group.IsSolvable C) (hle : B ≤ C) (hs : G.Connected S) (h₁ : 1 ∈ S)
    (hin : S ⊆ C) : S ⊆ B := by
  have h' := subset_neutral hin hs h₁
  rwa [h.neutral_eq hc sol hle] at h'

theorem Connected.into_neutral (h : G.Connected (B : Set (G.Point K)))
    (f : G.Hom G) (hf : ∀ b ∈ B, f.point b ∈ C) : ∀ b ∈ B, f.point b ∈ neutral C := by
  have hs : (fun x : G.Point K => f.point x) '' (B : Set (G.Point K)) ⊆ C := by
    rintro _ ⟨b,hb,rfl⟩
    exact hf b hb
  have hh := subset_neutral hs (h.image f) ⟨1,B.one_mem,map_one _⟩
  exact fun b hb => hh ⟨b,hb,rfl⟩

theorem Closed.inverse_conjugate [Algebra.FiniteType K A] (h : G.Closed S)
    (hg : ∀ x ∈ S, g⁻¹*x*g ∈ S) : ∀ x ∈ S, g*x*g⁻¹ ∈ S := by
  let := Algebra.FiniteType.isNoetherianRing K A
  let : WellFoundedGT (Ideal A) := IsNoetherian.wf inferInstance
  let D (k : G.Point K) : Set (G.Point K) := {x | k*x*k⁻¹ ∈ S}
  obtain ⟨k,_,hm⟩ := exists_maximalFor_of_wellFoundedGT (fun _ => True)
    (fun k => vanishIdeal (D k)) ⟨1,trivial⟩
  have hd : D (g*k) ⊆ D k := by
    intro x hx
    have hh := hg _ hx
    change g⁻¹*(g*k*x*(g*k)⁻¹)*g ∈ S at hh
    change k*x*k⁻¹ ∈ S
    simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using hh
  have hle : vanishIdeal (D (g*k)) ≤ vanishIdeal (D k) :=
    hm trivial (fun _ ha y hy => ha y (hd hy))
  have hclosed (u : G.Point K) : G.Closed (D u) := by
    simpa only [D,Set.preimage,conjugate_at,inv_inv] using h.pull (conjugate u⁻¹)
  have he : D k ⊆ D (g*k) := fun y hy => (hclosed _).test (fun _ ha => hle ha y hy)
  intro x hx
  have h1 : k⁻¹*x*k ∈ D k := by
    change k*(k⁻¹*x*k)*k⁻¹ ∈ S
    simpa only [mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] using hx
  have h2 := he h1
  change g*k*(k⁻¹*x*k)*(g*k)⁻¹ ∈ S at h2
  simpa only [mul_inv_rev,mul_assoc,mul_inv_cancel_left] using h2

end
end CharTwo.AffineGroup
