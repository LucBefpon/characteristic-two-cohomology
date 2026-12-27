import MarkBridgeInterval
import SchemeMarkedLeading

/-!
# The restriction square on the tangent rings in the proof of Theorem C

Read the coefficient of each homogeneous term from the two compatible
completed products. These are the full graded rings of the local rings.
-/
namespace MarkBridge
noncomputable section
open CharTwo.Symbol CharTwo.OrbitOpen PhaseTwo.Multiplicity PhaseTwo.OrbitFieldGradedLocal
open PhaseTwo.Manuscript.Local PhaseTwo.Manuscript.Local.Germ IsLocalRing
open SchemeMarked
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    {p : A →ₐ[K] B} {q : S →ₐ[K] T}
    {u : A →ₐ[K] K} {x : B →ₐ[K] K} {w : S →ₐ[K] K} {y : T →ₐ[K] K}
    {n : ℕ}

theorem germ_power (hu : x.comp p = u) (t : ℕ) (b : Stalk u)
    (hb : b ∈ maximalIdeal (Stalk u) ^ t) :
    germMap p hu b ∈ maximalIdeal (Stalk x) ^ t := by
  rw [← eval_ker u] at hb
  rw [← eval_ker x]
  exact preserves_power (Formal.local_point hu) t hb

/-- The vertical map is defined using the actual pullback of germs. -/
def tangentMap (hu : x.comp p = u) :
    Tangent (maximalIdeal (Stalk u)) →ₐ[K] Tangent (maximalIdeal (Stalk x)) :=
  mapGrAlg (W := adic (maximalIdeal (Stalk u))) (V := adic (maximalIdeal (Stalk x)))
    (germMap p hu) (germ_power hu)

theorem tangentMap_term (hu : x.comp p = u) {t : ℕ} {b : Stalk u}
    (hb : b ∈ maximalIdeal (Stalk u) ^ t) :
    tangentMap hu (term (CharTwo.Symbol.adic (maximalIdeal (Stalk u))) t b hb) =
      term (CharTwo.Symbol.adic (maximalIdeal (Stalk x))) t (germMap p hu b) (germ_power hu t b hb) :=
  mapGrAlg_term (W := adic (maximalIdeal (Stalk u))) (V := adic (maximalIdeal (Stalk x)))
    (germMap p hu) (germ_power hu) hb

theorem tangentMap_localized (hu : x.comp p = u) :
    tangentMap hu = localized (gradedArrow hu) := by
  subst u
  exact (localized_morphism p x).symm

private theorem high_degree {t : ℕ} (F : Arrow (Germ.eval u) (Germ.eval (origin w n)))
    {b : Stalk u} (hb : b ∈ maximalIdeal (Stalk u) ^ t) (d : Fin n →₀ ℕ) (hd : ¬d.degree ≤ t) :
    (productCone F (term (CharTwo.Symbol.adic (maximalIdeal (Stalk u))) t b hb)).coeff d = 0 := by
  have h := (productCone_degree F t _).mp
    (PhaseTwo.Multiplicity.mem_piece.mpr ⟨b, hb, rfl⟩) d
  exact h.resolve_left (fun ht => hd ht.1)

namespace Comparison
variable (L : Comparison p q x y u w n)

theorem leading {t : ℕ} {b : Stalk u} (hb : b ∈ maximalIdeal (Stalk u) ^ t)
    (d : Fin n →₀ ℕ) :
    (productCone L.closed.arrow (tangentMap L.left
      (term (CharTwo.Symbol.adic (maximalIdeal (Stalk u))) t b hb))).coeff d =
    tangentMap L.right ((productCone L.ambient.arrow
      (term (CharTwo.Symbol.adic (maximalIdeal (Stalk u))) t b hb)).coeff d) := by
  rw [tangentMap_term L.left hb]
  have hb' := germ_power L.left t b hb
  by_cases hd : d.degree ≤ t
  · let a := complete (Germ.eval u) b
    obtain ⟨c, hc⟩ := jet_surj (Germ.eval w) (t-d.degree)
      (projectJet (Germ.eval w) (t-d.degree) (MvPowerSeries.coeff d (productIso L.ambient.arrow a)))
    obtain ⟨hc₀, h₁⟩ := productCone_leading L.ambient.arrow a hb rfl d hd hc
    have hc' : jet (Germ.eval y) (t-d.degree) (germMap q L.right c) =
        projectJet (Germ.eval y) (t-d.degree)
          (MvPowerSeries.coeff d (productIso L.closed.arrow (completedMap L.left a))) := by
      rw [product_coeff L.left L.right L.germs.square, completedMap, Formal.pull_project,
        ← hc, Formal.jets_apply]
    obtain ⟨_, h₂⟩ := productCone_leading L.closed.arrow (completedMap L.left a) hb' rfl d hd hc'
    rw [h₁, tangentMap_term L.right hc₀]
    exact h₂
  rw [high_degree L.closed.arrow hb' d hd, high_degree L.ambient.arrow hb d hd, map_zero]

/-- On the two total tangent rings the induced vertical map restricts
each coefficient and keeps every affine coordinate in degree one. -/
theorem tangent :
    Cartesian (A := MvPolynomial (Fin n) (Tangent (maximalIdeal (Stalk w))))
      (T := MvPolynomial (Fin n) (Tangent (maximalIdeal (Stalk y))))
      (productCone L.ambient.arrow).toAlgHom (tangentMap L.left)
      (productCone L.closed.arrow).toAlgHom (MvPolynomial.mapAlgHom (σ := Fin n) (tangentMap L.right)) := by
  apply cartesian_equivs
  intro b
  induction b using gr_induction _ with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | hom t a ha =>
    apply MvPolynomial.ext
    intro d
    refine (L.leading ha d).trans ?_
    exact (MvPolynomial.coeff_map _ _ _).symm

end Comparison
end
end MarkBridge

#print axioms MarkBridge.germ_power
#print axioms MarkBridge.tangentMap
#print axioms MarkBridge.tangentMap_term
#print axioms MarkBridge.tangentMap_localized
#print axioms MarkBridge.Comparison.leading
#print axioms MarkBridge.Comparison.tangent
