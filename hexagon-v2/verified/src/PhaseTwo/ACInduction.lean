import PhaseTwo.ACReciprocal

/-! # Induction on torus and simple-root generators -/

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


variable {μ : F.P} {f : A}

def rootAt (p : d.RootGroups) (i : Node d) : d.Root i.val :=
  p.root i.val (node_root i)

def leftPreserves (P : G.Point K → Prop) : Subgroup (G.Point K) where
  carrier := {g | ∀ h : G.Point K, P (g*h) ↔ P h}
  one_mem' := fun h => by rw [one_mul]
  mul_mem' := by
    intro u v hu hv h
    rw [mul_assoc,hu,hv]
  inv_mem' := by
    intro u hu h
    simpa only [mul_inv_cancel_left] using (hu (u⁻¹*h)).symm

omit [IsAlgClosed K] [Algebra.FiniteType K A] [CharP K 2] in
theorem leftPreserves_of {P : G.Point K → Prop} {g : G.Point K}
    (h : ∀ u, P u → P (g*u)) (h' : ∀ u, P u → P (g⁻¹*u)) : g ∈ leftPreserves P := by
  intro u
  exact ⟨fun hu => by simpa only [inv_mul_cancel_left] using h' _ hu,h u⟩

theorem by_simple (red : G.Reductive) (p : d.RootGroups) (P : G.Point K → Prop) (he : P 1)
    (ht : ∀ t g, P g → P (F.T.τ t * g))
    (hr : ∀ (i : Node d) (x : K) (g : G.Point K), P g →
      P ((rootAt p i).plus.u x * g) ∧ P ((rootAt p i).minus.u x * g))
    (g : G.Point K) : P g := by
  have hall : leftPreserves P = ⊤ := by
    apply LeviCheck.Position.simple_generate red d p
    · rintro _ ⟨t,rfl⟩
      exact leftPreserves_of (ht t) (by rw [← map_inv]; exact ht t⁻¹)
    intro a ha hs x
    let i : Node d := ⟨a,hs⟩
    refine ⟨leftPreserves_of (fun u hu => (hr i x u hu).1) ?_,
      leftPreserves_of (fun u hu => (hr i x u hu).2) ?_⟩
    · rw [Parameter.involution]; exact fun u hu => (hr i x u hu).1
    · rw [Parameter.involution]; exact fun u hu => (hr i x u hu).2
  have hg : g ∈ leftPreserves P := by rw [hall]; exact Subgroup.mem_top _
  simpa only [mul_one] using (hg 1).mpr he

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem SectionWeight.at_one (h : SectionWeight d lam μ f) (hne : μ ≠ lam) :
    (1 : G.Point K).eval f = 0 := by
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := d.weights.separate hne
  change F.T.χ μ (F.T.τ t) ≠ F.T.χ lam (F.T.τ t) at ht
  rw [F.T.χ_apply,F.T.χ_apply] at ht
  have he := congrArg (fun x : A => G.regular x 1) (h.scale t)
  change G.regular (G.regularL (F.T.τ t) f) 1 = G.regular ((character μ t : K) • f) 1 at he
  rw [regular_left,mul_one,← one_mul (F.T.τ t)⁻¹,d.inducedSpace_torus h.section_mem,
    map_smul,Pi.smul_apply,smul_eq_mul] at he
  by_contra hf
  exact ht (mul_right_cancel₀ hf he.symm)

theorem SectionWeight.neutral_zero (h : SectionWeight d lam 0 f) (red : G.Reductive)
    (p : d.RootGroups) (hl : lam ≠ 0) (hr : ∀ i : Node d, Neutral (rootAt p i) f) :
    f = 0 := by
  have hh (g : G.Point K) : G.regularL g f = f := by
    apply by_simple red p (fun x => G.regularL x f = f) (by rw [map_one,one_apply_eq_self])
    · intro t y hy
      rw [map_mul,mul_apply_eq_comp,hy,h.scale,character_zero,Units.val_one,one_smul]
    intro i t y hy
    rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,hy,(hr i).up,(hr i).down]
    exact ⟨rfl,rfl⟩
  apply G.separating_of_smooth red.smooth
  intro g
  have he := congrArg (fun x : A => G.regular x 1) (hh g⁻¹)
  change G.regular (G.regularL g⁻¹ f) 1 = G.regular f 1 at he
  rw [regular_left,inv_inv,mul_one,regular_apply,regular_apply,h.at_one (Ne.symm hl)] at he
  rw [he,map_zero]

theorem principal_extreme (red : G.Reductive) (hd : d.Dominant lam) :
    Extreme d lam lam (principalMinor red F d lam hd) := by
  have h := principalMinor_spec red F d lam hd
  refine ⟨⟨(induced_iff (G.separating_of_smooth red.smooth)).mpr ⟨h.torus,h.lower⟩,?_⟩,rfl⟩
  rintro _ ⟨t,rfl⟩
  change G.regularL (F.T.τ t) _ = F.T.χ lam (F.T.τ t) • _
  rw [F.T.χ_apply]
  exact principalMinor_left_torus red F d hd t

end
end CharTwo.PhaseTwo.AC
