import PhaseTwo.ManuscriptPicardAbelian

/-!
# Vanishing on the common kernel of all characters

The determinant of a suitable projected translation separates distinct
cosets of a perfect subgroup. Torus splitting identifies its character
components.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000
namespace FlagImage

open CharTwo CharTwo.AffineGroup CharTwo.Projective CharTwo.Symbol
variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {ρ : CharTwo.Symbol.Action K (G.Point K) V} {v : V} {D : Set V}
    {a : A} {p : ℕ}

variable {S : Subgroup (G.Point K)} [S.Normal] {r : ℕ} {T : G.Torus r}
    [Algebra.FiniteType K A] [IsAlgClosed K] [IsDomain A]

theorem separation (hT : T.τ.range ⊔ S = ⊤) (hs : _root_.commutator S = ⊤)
    {x : G.Point K} (hx : ∀ χ : G.NaturalCharacter, χ.hom K x = 1)
    (ha : ∀ g ∈ S, g.eval a = 0) : x.eval a = 0 := by
  let W := Vertex.orbitSpan G a ⊓ (vanishIdeal (S : Set (G.Point K))).restrictScalars K
  have hw : Weights.Stable (G.regularL.comp S.subtype) W := by
    intro s b hb
    refine ⟨orbitSpan_stable G a s.val _ hb.1,?_⟩
    intro x hx
    change x.eval (G.regularL s.val b) = 0
    rw [left]
    exact hb.2 _ (S.mul_mem (S.inv_mem s.property) hx)
  let := Vertex.orbit_finite G a
  let := Submodule.finiteDimensional_of_le (S₂ := Vertex.orbitSpan G a)
    (show W ≤ _ from inf_le_left)
  have he (w : A) (h : w ∈ W) : G.ε w = 0 := h.2 _ S.one_mem
  let w : W := ⟨a,Vertex.orbit_mem G a,ha⟩
  by_contra hn
  have hz : G.ε (G.regularL x⁻¹ a) ≠ 0 := by
    change (1 : G.Point K).eval _ ≠ 0
    rwa [left,inv_inv,mul_one]
  obtain ⟨P,hP,hv⟩ := projection W G.ε.toLinearMap he hz
  obtain ⟨b,hb⟩ := minor W P G
  have hf : Fixed S b := by
    intro g s h
    let f := (LinearMap.det.comp hw.restrict).toHomUnits
    have h₁ : f ⟨s,h⟩ = 1 := Group.Abelianization.commutator_le_ker f
      (show (⟨s,h⟩ : S) ∈ _root_.commutator S by rw [hs];trivial)
    have hd : LinearMap.det (hw.restrict ⟨s,h⟩) = 1 := congrArg Units.val h₁
    rw [hb,hb,shifted W P hw g (⟨s,h⟩ : S),map_mul,hd,mul_one]
  have hu : op W P (1 : G.Point K) = LinearMap.id := by
    apply LinearMap.ext
    intro b
    change P (G.regularL 1 b.val) = _
    rw [map_one,one_apply_eq_self,hP]
    rfl
  have hk : LinearMap.ker (op W P x⁻¹) ≠ ⊥ := by
    intro h
    have hw' := (LinearMap.ker_eq_bot.mp h) (show op W P x⁻¹ w = op W P x⁻¹ 0 by
      rw [map_zero];exact hv)
    exact hn (by rw [show a = 0 from congrArg Subtype.val hw',map_zero])
  have eq := fixed_characters hT hf (x := x⁻¹) (fun χ => by rw [map_inv,hx,inv_one])
  rw [hb,hb,hu,LinearMap.det_id,LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk] at eq
  exact zero_ne_one eq

end FlagImage

end PhaseTwo.ManuscriptPicard.Unipotent
