import CharTwo.SymbolOrbitCount
import CharTwo.SymbolActions

/-!
# Height pieces of the punctured section ring

Taking coefficients in the conjugated polynomial family is a linear
intertwiner from the diagonal action to the left regular action. It
therefore maps two-sided stages into the bounded parts of the section
ring. We bound those parts via the actual regular matrix coefficients.
-/
namespace CharTwo
open Symbol
noncomputable section
set_option autoImplicit false

theorem comap_range_bound {K V M : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup M] [Module K M] (f : V →ₗ[K] M) (hf : Function.Injective f)
    (U : Submodule K M) [Module.Finite K ↥(f.range ⊓ U)] :
    Module.Finite K (U.comap f) ∧
      Module.finrank K (U.comap f) ≤ Module.finrank K ↥(f.range ⊓ U) := by
  let j : U.comap f →ₗ[K] ↥(f.range ⊓ U) :=
    (f.domRestrict (U.comap f)).codRestrict (f.range ⊓ U)
      (fun x => ⟨⟨x.val,rfl⟩,x.property⟩)
  have hj : Function.Injective j := by
    intro x y h
    exact Subtype.ext (hf (congrArg (fun z : ↥(f.range ⊓ U) => z.val) h))
  exact ⟨Module.Finite.of_injective j hj, LinearMap.finrank_le_finrank_of_injective hj⟩

namespace AffineGroup.Arc
open Vertex Polynomial

variable {K A Λ : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} (c : G.Arc K) {W : Weights K (G.Point K) Λ} {r : Doubled W}

def orbitCoeff (n : ℕ) : A →ₗ[K] A where
  toFun a := (c.orbit.family a).coeff n
  map_add' a b := by rw [map_add, coeff_add]
  map_smul' a b := by rw [map_smul]; rfl

theorem orbitCoeff_act (n : ℕ) (g : G.Point K) (a : A) :
    c.orbitCoeff n (G.diagonal g a) = G.regularL g (c.orbitCoeff n a) := by
  change (c.orbit.family ((conjugate g).pull a)).coeff n = Arc.leftPull g _
  rw [c.orbit_conjugate]
  exact coeff_map _ n

variable [CharP K 2] [Algebra.FiniteType K A] [IsReduced A] (ht : c.tangent ≠ 0)

/-- The image in the group coordinate ring obtained by orbit evaluation. -/
def sectionImage : Submodule K A := (c.evSections ht).toLinearMap.range

theorem sectionImage_stable : Weights.Stable G.regularL (c.sectionImage ht) := by
  rintro g _ ⟨x,rfl⟩
  exact ⟨actSections g x,c.evSections_act ht g x⟩

variable (d : W.Split G.regularL)

def target (n : ℕ) : Submodule K ↥(Puncture G.polyD) :=
  (d.level (heightCut n)).comap (c.evSections ht).toLinearMap

theorem mem_target (n : ℕ) (x : Puncture G.polyD) :
    x ∈ c.target ht d n ↔ c.evSections ht x ∈ d.level (heightCut n) := Iff.rfl

theorem target_exhaust (x : Puncture G.polyD) : ∃ n, x ∈ c.target ht d n :=
  regularL_exhaust d (c.evSections ht x)

variable [IsReduced ↥(Puncture G.polyD)] (dom : Function.Injective c.orbit.coneVelocity)

theorem target_compatible (b : TwoSided r) (smooth : G.Smooth)
    (n q : ℕ) (x : G.T) (hx : x ∈ b.source n) (hq : x ∈ c.orbit.order q) :
    c.orbit.sectionMap smooth dom (term c.orbit.order q x hq) ∈ c.target ht d n := by
  rw [mem_target, c.evSections_sectionMap ht smooth dom hq]
  obtain ⟨a,ha,rfl⟩ := (b.mem_source _ _).mp hx
  exact b.diag.level_map d (c.orbitCoeff q) (c.orbitCoeff_act q) (b.tower.level _ ha)

/-- The Borel orbit data needed to control the highest-weight space of
all sections at once. The last field concerns ordinary, untwisted
regular functions on the group. -/
structure Upper (c : G.Arc K) (ht : c.tangent ≠ 0) (r : Doubled W) where
  d : W.Split G.regularL
  up : d.Raises
  down : d.Lowers
  dense : BorelDense W (c.sectionImage ht)
  cover : ∀ j, (∃ a : A, a ≠ 0 ∧ W.Highest G.regularL j a) →
    (∀ t ∈ baseTorus W (c.sectionImage ht), W.χ j t = 1) → ∃ n l, j = r.half n l

variable {c ht}

include dom in
theorem Upper.count (u : Upper c ht r) (b : TwoSided r)
    (perfect : ∀ x : K, ∃ z, z^2 = x)
    (sq : ∀ x, c.evSections ht x ∈ squares K A) (n : ℕ) :
    Module.Finite K (c.target ht u.d n) ∧
      Module.finrank K (c.target ht u.d n) ≤
      ∑ m ∈ Finset.range n, ∑ i, Module.finrank K (G.Induced W (r.half m i)) := by
  let := b.finite
  have hsq : ∀ a ∈ c.sectionImage ht, a ∈ squares K A := by
    rintro _ ⟨x,rfl⟩
    exact sq x
  have hp := orbit_peaks perfect u.up r (c.sectionImage_stable ht) u.dense hsq u.cover
  obtain ⟨hf,hr⟩ := upper_count perfect r u.down hsq hp n
  change Module.Finite K ↥((c.evSections ht).toLinearMap.range ⊓ u.d.level (heightCut n)) at hf
  obtain ⟨hfinite,hbound⟩ := comap_range_bound (c.evSections ht).toLinearMap
    (c.evSections_injective ht dom) (u.d.level (heightCut n))
  exact ⟨hfinite,hbound.trans hr⟩

end AffineGroup.Arc
end
end CharTwo
