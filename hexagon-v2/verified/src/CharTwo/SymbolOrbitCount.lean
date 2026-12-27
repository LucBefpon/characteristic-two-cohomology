import CharTwo.SymbolOrbit
import CharTwo.SymbolStageImage
import CharTwo.SymbolHighest

/-!
# Detecting inversion classes on a conjugacy orbit

A two-sided tower on the coordinate ring supplies a single-orbit
kernel criterion and a filtration by actual subspaces of the Tate
ring with the expected dimensions. The test is a coordinate-ring
homomorphism defined using the universal group point.
-/
namespace CharTwo.AffineGroup
open Symbol
noncomputable section
set_option autoImplicit false

variable {K A Λ : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}

def orbitValue (y : G.Point K) : A →ₐ[K] A :=
  (G.generic * base A y * G.generic⁻¹).eval

theorem orbitValue_left (y g : G.Point K) (a : A) :
    orbitValue y (G.diagonal g a) = G.regularL g (orbitValue y a) := by
  change ((conjugate g).point (G.generic * base A y * G.generic⁻¹)).eval a =
    (Point.extend (Arc.leftPull g) (G.generic * base A y * G.generic⁻¹)).eval a
  have h : Point.extend (Arc.leftPull g) G.generic = (base A g)⁻¹ * G.generic := rfl
  rw [conjugate_point, map_mul, map_mul, map_inv, extend_base, h]
  simp only [mul_inv_rev, inv_inv, mul_assoc]

theorem orbitValue_identity (y : G.Point K) (a : A) : G.ε (orbitValue y a) = y.eval a := by
  change (Point.extend G.ε (G.generic * base A y * G.generic⁻¹)).eval a = _
  have h : Point.extend G.ε G.generic = 1 := rfl
  rw [map_mul, map_mul, map_inv, extend_base, h, inv_one, one_mul, mul_one]
  rfl

theorem orbitValue_inv {y : G.Point K} (hy : y⁻¹ = y) (a : A) :
    orbitValue y (G.σ a) = orbitValue y a := by
  rw [orbitValue, ← Point.inv_eval, mul_inv_rev, inv_inv, mul_inv_rev, ← base_inv, hy, mul_assoc]

theorem orbitValue_kill [CharP K 2] {y : G.Point K} (hy : y⁻¹ = y) (a : A) :
    orbitValue y (a+G.σ a) = 0 := by
  let := G.coordinate_char
  rw [map_add, orbitValue_inv hy, CharTwo.add_self_eq_zero]

theorem orbitValue_zero (y g : G.Point K) (a : A) (ha : orbitValue y a = 0) :
    orbitValue y (G.diagonal g a) = 0 := by
  rw [orbitValue_left, ha, map_zero]

variable {W : Weights K (G.Point K) Λ} {r : Doubled W}

/-- Ordinary representation and big-cell input for a two-sided filtration. -/
structure TwoSided (r : Doubled W) where
  diag : W.Split G.diagonal
  raises : diag.Raises
  tower : Tower G.σ.toLinearMap diag
  cell : OppositeCell W
  normalizes : ∀ t ∈ W.torus, ∀ u ∈ W.upper, t⁻¹*u*t ∈ W.upper
  sectionAt : ∀ n i, NormalSection W (r.half n i)
  finite : ∀ n i, Module.Finite K (G.Induced W (r.half n i))

namespace TwoSided
variable (b : TwoSided r)

def lines (n : ℕ) : Lines r n (fun i => ↥(G.Induced W (r.half n i))) where
  act i := inducedAct W (r.half n i)
  v i := (b.sectionAt n i).f
  weight i := ((b.sectionAt n i).highest b.cell b.normalizes).1
  line i x hx := ⟨_,(b.sectionAt n i).line b.cell x hx⟩

/-- The quotient decompositions with nonvanishing of their normalized
matrix coefficients on the selected conjugacy orbit. -/
def At (y : G.Point K) : Prop := b.tower.Realized b.lines (orbitValue y).toLinearMap

/-- The finite subspaces of the global multiplicative Tate quotient. -/
def source (n : ℕ) : Submodule K G.T := (b.tower.P n).image

theorem mem_source (n : ℕ) (x : G.T) :
    x ∈ b.source n ↔ ∃ a : Frontier.Tate.fixedRing G.σ.toRingHom,
      a.val ∈ (b.tower.P n).space ∧ Symbol.cls _ a = x := (b.tower.P n).mem_image x

theorem source_exhaust (x : G.T) : ∃ n, x ∈ b.source n := by
  obtain ⟨a,rfl⟩ := Symbol.cls_surjective _ x
  obtain ⟨n,hn⟩ := b.tower.exhaust a.val
  exact ⟨n,(b.mem_source _ _).mpr ⟨a,hn,rfl⟩⟩

variable {b} {y : G.Point K} (h : b.At y)

theorem At.mono (h : b.At y) : Monotone b.source := by
  have hm : Monotone fun n => (b.tower.P n).space := Tower.Realized.mono h
  exact fun i j hij => (b.tower.P i).image_mono _ (hm hij)

variable [CharP K 2]

theorem At.detect (h : b.At y) (perfect : ∀ x : K, ∃ z, z^2 = x)
    (hy : y⁻¹ = y) (a : Frontier.Tate.fixedRing G.σ.toRingHom)
    (ha : orbitValue y a.val = 0) : ∃ x, x + G.σ x = a.val := by
  let := b.finite
  exact Tower.Realized.detect h perfect G.involutive b.raises (orbitValue_kill hy)
    (orbitValue_zero y) G.diagonal_inv _ a.property ha

theorem At.size (h : b.At y) (perfect : ∀ x : K, ∃ z, z^2 = x)
    (hy : y⁻¹ = y) (n : ℕ) :
    Module.Finite K (b.source n) ∧ Module.finrank K (b.source n) =
      ∑ m ∈ Finset.range n, ∑ i, Module.finrank K (G.Induced W (r.half m i)) := by
  let := b.finite
  obtain ⟨hd,hf,hr⟩ := Tower.Realized.count h perfect G.involutive b.raises
    (orbitValue_kill hy) (orbitValue_zero y) G.diagonal_inv n
  obtain ⟨hfin,he⟩ := (b.tower.P n).image_size (orbitValue y).toLinearMap
    (orbitValue_kill hy) hd
  exact ⟨hfin,he.trans hr⟩

theorem At.orbit_injective {c : G.Arc K} (h : b.At (c.specialize 1))
    (perfect : ∀ x : K, ∃ z, z^2 = x) : Function.Injective c.orbit.evaluate :=
  c.orbit_injective (h.detect perfect (c.specialize_inv 1))

end TwoSided
end
end CharTwo.AffineGroup
