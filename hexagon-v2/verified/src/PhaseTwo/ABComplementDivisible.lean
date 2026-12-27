import PhaseTwo.ABComplementClosed

/-! # Surjectivity on torus points dual to any injected lattice -/

namespace PhaseTwo.ABComplement
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
open CharTwo.AstraSprint.Levi
open scoped commutatorElement
open Polynomial CharTwo.Lattice Algebra.TensorProduct

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r : ℕ} {T : G.Torus r} {η : Lattice r} {x y u v : G.Point K}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {w w' a b : G.Point R}
open PhaseTwo.Rep


theorem divisible (K : Type) [Field K] [IsAlgClosed K] (n : ℤ) (hn : n ≠ 0)
    (x : Additive Kˣ) : ∃ y : Additive Kˣ, n • y = x := by
  obtain ⟨t,ht⟩ := roots_units (Additive.toMul x) (Int.natAbs_pos.mpr hn)
  have he : t ^ |n| = Additive.toMul x := by rw [← Int.natCast_natAbs,zpow_natCast,ht]
  rcases le_total 0 n with h|h
  · rw [abs_of_nonneg h] at he
    exact ⟨Additive.ofMul t,congrArg Additive.ofMul he⟩
  rw [abs_of_nonpos h,zpow_neg] at he
  exact ⟨Additive.ofMul t⁻¹,congrArg Additive.ofMul ((inv_zpow _ _).trans he)⟩

theorem units_injective (K : Type) [Field K] [IsAlgClosed K] :
    Bar.IsInjectiveModule ℤ (Additive Kˣ) := by
  apply Vertex.Injective.baer_iff.mp
  intro I f
  let d := Submodule.IsPrincipal.generator I
  let x : I := ⟨d,Submodule.IsPrincipal.generator_mem I⟩
  have hs (a : I) : ∃ n : ℤ, n • x = a := by
    have ha : a.val ∈ Submodule.span ℤ {d} := by
      rw [show d = _ from rfl,Submodule.IsPrincipal.span_singleton_generator]
      exact a.property
    obtain ⟨n,hn⟩ := Submodule.mem_span_singleton.mp ha
    exact ⟨n,Subtype.ext hn⟩
  by_cases hd : d = 0
  · have hx : x = 0 := Subtype.ext hd
    refine ⟨0,fun a => ?_⟩
    obtain ⟨n,rfl⟩ := hs a
    rw [hx,smul_zero,map_zero,smul_zero]
  obtain ⟨y,hy⟩ := divisible K d hd (f x)
  refine ⟨y,fun a => ?_⟩
  obtain ⟨n,rfl⟩ := hs a
  rw [map_smul,← hy,← mul_smul]
  rfl

def evaluates (t : TorusPoints K r) : Lattice r →ₗ[ℤ] Additive Kˣ where
  toFun a := Additive.ofMul (character a t)
  map_add' a b := congrArg Additive.ofMul (character_add a b t)
  map_smul' n a := congrArg Additive.ofMul (character_smul n a t)

theorem evaluates_onto (g : Lattice r →ₗ[ℤ] Additive Kˣ) :
    ∃ t : TorusPoints K r, evaluates t = g := by
  let t : TorusPoints K r := fun i => Additive.toMul (g (unitVector i))
  refine ⟨t,LinearMap.ext fun a => ?_⟩
  have ht (i : Fin r) : evaluates t (unitVector i) = g (unitVector i) :=
    congrArg Additive.ofMul (character_unit t i)
  conv_lhs => rw [← sum_unit a]
  conv_rhs => rw [← sum_unit a]
  simp only [map_sum,map_smul,ht]

theorem pull_onto (K : Type) [Field K] [IsAlgClosed K] {s : ℕ}
    {f : Lattice s →ₗ[ℤ] Lattice r} (hf : Function.Injective f) :
    Function.Surjective (pullPoints K f) := by
  intro t
  obtain ⟨g,hg⟩ := units_injective K f hf (evaluates t)
  obtain ⟨u,rfl⟩ := evaluates_onto g
  refine ⟨u,funext fun i => ?_⟩
  rw [← character_unit (pullPoints K f u) i,character_pull,← character_unit t i]
  exact congrArg Additive.toMul (LinearMap.congr_fun hg (unitVector i))

end
end PhaseTwo.ABComplement
