import PhaseTwo.ManuscriptEmbeddingModelEquation
import PhaseTwo.ManuscriptEmbeddingHighest

/-!
# The invariant ideal of denominators of integral fractions
-/
namespace PhaseTwo.ManuscriptEmbedding.Model
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace CharTwo.Symbol
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

def conductor (S : Type) [CommRing S] : Ideal S where
  carrier := {s | ∀ a b : S, b ≠ 0 → Equation a b → b ∣ s * a}
  zero_mem' a b _ _ := by rw [zero_mul]; exact dvd_zero b
  add_mem' hx hy a b hb he := by rw [add_mul]; exact dvd_add (hx a b hb he) (hy a b hb he)
  smul_mem' x y hy a b hb he := by
    rw [smul_eq_mul, mul_assoc]
    exact dvd_mul_of_dvd_right (hy a b hb he) _

theorem translate_conductor (Y : G.AlgebraAction S) (g : G.Point K) {s : S}
    (hs : s ∈ conductor S) : Y.act g s ∈ conductor S := by
  have inv (z : S) : Y.act g (Y.act g⁻¹ z) = z := Canonical.act_inv_apply Y g z
  intro a b hb he
  have hn : Y.act g⁻¹ b ≠ 0 := fun h => hb (by rw [← inv b,h,map_zero])
  have h := map_dvd (Y.act g) (hs _ _ hn (he.map (Y.act g⁻¹).toRingHom))
  change Y.act g (Y.act g⁻¹ b) ∣ Y.act g (s * Y.act g⁻¹ a) at h
  rwa [map_mul,inv,inv] at h

theorem stable (F : G.Flag) (Y : G.AlgebraAction S) :
    BStable F Y (conductor S) :=
  ⟨fun _ _ h => translate_conductor Y _ h,fun _ _ _ h => translate_conductor Y _ h⟩

end
end PhaseTwo.ManuscriptEmbedding.Model
