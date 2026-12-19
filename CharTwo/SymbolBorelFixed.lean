import CharTwo.SymbolSubgroupFamilies

/-!
# Borel fixed point theorem for projective invariant cones

In a minimal invariant subspace meeting the cone away from the
origin, an invariant hyperplane misses the entire projective locus.
The connected orbit therefore stays on a single line.
-/
namespace CharTwo.AffineGroup
open Symbol
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] [AddCommGroup V] [Module K V] [Module.Finite K V]
    {G : AffineGroup K A} {B : Subgroup (G.Point K)} {π : Action K B V} {D : Set V}

theorem SolvableConnected.fixed_on (h : G.SolvableConnected B)
    (reg : RegularOn π) (hs : Projective.Cone π D) :
    ∃ x ∈ D, x ≠ 0 ∧ ∀ b : B, ∃ c : K, π b x = c • x := by
  obtain ⟨v,hv,hn⟩ := hs.nonempty
  let good (W : Submodule K V) := Weights.Stable π W ∧ ∃ x ∈ W, x ∈ D ∧ x ≠ 0
  obtain ⟨W,⟨hw,x,hx,hxD,hxn⟩,hm⟩ := exists_minimalFor_of_wellFoundedLT good
    (fun W => Module.finrank K W)
    ⟨⊤,fun _ _ _ => Submodule.mem_top,v,Submodule.mem_top,hv,hn⟩
  let y : W := ⟨x,hx⟩
  have hy : y ≠ 0 := fun he => hxn (congrArg Subtype.val he)
  let : Nontrivial W := ⟨y,0,hy⟩
  let E := W.subtype ⁻¹' D
  have hE : Projective.Closed K E := hs.closed.preimage _
  obtain ⟨e,he,he'⟩ := h.hyperplane (reg.restrict hw)
  have he₀ : ∀ z ∈ E, e z = 0 → z = 0 := by
    intro z hz hz'
    by_contra hn'
    let S := (LinearMap.ker e).map W.subtype
    have hS : good S := ⟨hw.map_subtype he',z.val,⟨z,hz',rfl⟩,hz,fun heq => hn' (Subtype.ext heq)⟩
    have hle : S ≤ W := W.map_subtype_le _
    have hEq : S = W := Submodule.eq_of_le_of_finrank_le hle
      (hm hS (Submodule.finrank_mono hle))
    apply he
    apply LinearMap.ext
    intro u
    have hu : u.val ∈ S := by rw [hEq];exact u.property
    obtain ⟨w,hw,heq⟩ := hu
    have hu' : w = u := Subtype.ext heq
    exact LinearMap.mem_ker.mp (hu' ▸ hw)
  have hreg := reg.restrict hw
  have h₁ : hw.restrict 1 y ≠ 0 := action_nonzero _ hy 1
  refine ⟨x,hxD,hxn,fun b => ?_⟩
  obtain ⟨c,hc⟩ := h.2.1.proportional h.1 (hreg y) hE
    (fun b c => hs.stable b c x hxD) he₀ h₁ b
  rw [map_one,one_apply_eq_self] at hc
  exact ⟨c,congrArg Subtype.val hc⟩

theorem SolvableConnected.fixed (h : G.SolvableConnected B) {ρ : Action K (G.Point K) V}
    (reg : Flag.RegularCoefficients ρ) (hs : Projective.Cone ρ D) :
    ∃ x ∈ D, x ≠ 0 ∧ ∀ b ∈ B, ∃ c : K, ρ b x = c • x := by
  have hD : Projective.Cone (ρ.comp B.subtype) D :=
    ⟨hs.closed,fun b => hs.stable b.val,hs.nonempty⟩
  obtain ⟨x,hx,hn,he⟩ := h.fixed_on (reg.onSubgroup B) hD
  exact ⟨x,hx,hn,fun b hb => he ⟨b,hb⟩⟩

end
end CharTwo.AffineGroup
