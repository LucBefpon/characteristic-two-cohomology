import CanonicalOrbitBaseAction
import CanonicalOrbitVector

/-!
The top symbol on the first-invariant ring. For surjectivity of the frame
map, a ratio upstairs first descends to the stationary ring, then a
relative functional taking the value one descends it to first invariants.
-/

noncomputable section
namespace CanonicalOrbit.ChoiceBridge
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.OrbitRank CharTwo.AstraSprint.Lines
open CharTwo.Vertex.FRegular
open PhaseTwo.Orbit PhaseTwo.ManuscriptVolume PhaseTwo.OrbitFieldGradedLocal
open PhaseTwo.ManuscriptPicard (Frame poly)
open Commutator
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 190000

variable {K A : Type} [Field K] [IsAlgClosed K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
  (red : G.Reductive) (x : Null G)

theorem base_char : CharP (lieRing red x) 2 := by
  let := coord_domain red x
  exact CharP.of_ringHom_of_ne_zero (algebraMap K (lieRing red x)) 2 (by decide)

attribute [local instance] base_char

/-- The orbit pullback on the base is the composite through the same normalization. -/
abbrev baseMap : lieRing red x →ₐ[K] A := (S red x).val.comp (incl red x)

theorem base_injective : Function.Injective (baseMap red x) :=
  Subtype.val_injective.comp (incl_inj red x)

private theorem base_translate (g u : G.Point K) (b : lieRing red x) :
    u.eval (baseMap red x ((baseAction red x).act g b)) =
      (g⁻¹ * u).eval (baseMap red x b) := by
  rw [baseMap, AlgHom.comp_apply, ← incl_act]
  exact translated_value red x g u (incl red x b)

private theorem base_smooth [Algebra.FiniteType K (lieRing red x)] (u : G.Point K) :
    ringKrullDim (lieRing red x) =
      Module.finrank K (tangentSpace (u.eval.comp (baseMap red x))) := by
  let := coord_domain red x
  have sep := G.separating_of_smooth red.smooth
  apply (PhaseTwo.ManuscriptOrbit.Smooth.regular_iff _).mp
  apply regular_dense sep (baseAction red x)
  intro a b he
  apply base_injective red x
  apply sep
  intro v
  have eval (c : lieRing red x) :
      (v*u⁻¹).eval ((baseAction red x).orbitAt (u.eval.comp (baseMap red x)) c) =
        v.eval (baseMap red x c) := by
    rw [orbitAt_eval, AlgHom.comp_apply, base_translate, inv_inv, inv_mul_cancel_right]
  rw [← eval, ← eval, he]

variable {D : ℕ} {I : poly K (Fin D) (lieRing red x)}

private theorem base_frame [Algebra.FiniteType K (lieRing red x)]
    (hD : ringKrullDim (lieRing red x) = ↑D) (hn : ∃ v, I.val v ≠ 0)
    (hg : ∀ (g : G.Point K) v, I.val ((baseAction red x).act g ∘ v) =
      (baseAction red x).act g (I.val v)) :
    Frame (baseMap red x) (fun v => baseMap red x (I.val v)) := by
  have h : Jacobian K I.val := I.property
  refine ⟨?_, fun p => ?_, fun p => ?_⟩
  · constructor
    · intro v i a b
      rw [h.add, map_add]
    · intro v i a b
      rw [h.mul, map_add, map_mul, map_mul]
    · intro v i a
      rw [h.constant, map_zero]
    intro v i j hij
    rw [h.repeat' _ _ _ hij, map_zero]
  · rw [Fintype.card_fin]
    exact_mod_cast (base_smooth red x (⟨p⟩ : G.Point K)).symm.trans hD
  obtain ⟨v, hv⟩ := hn
  obtain ⟨g, hg'⟩ := seen red x ((map_ne_zero_iff _ (incl_inj red x)).mpr hv)
  let u : G.Point K := ⟨p⟩
  refine ⟨(baseAction red x).act (u*g⁻¹) ∘ v, ?_⟩
  change u.eval (baseMap red x (I.val _)) ≠ 0
  rw [hg, base_translate, mul_inv_rev, inv_inv, inv_mul_cancel_right]
  exact hg'

/-- The coefficient of a second polyvector in the open frame descends
through the inclusion by applying t to a multiple of a top input. -/
theorem base_spans [Algebra.FiniteType K (lieRing red x)]
    (h : Frame (baseMap red x) (fun v => baseMap red x (I.val v)))
    (hit : letI := (incl red x).toAlgebra
           ∃ (t : S red x →ₗ[lieRing red x] lieRing red x) (z : S red x), t z = 1) :
    Function.Bijective (fun b : lieRing red x => b • I) := by
  let := red.domain
  let := (incl red x).toAlgebra
  obtain ⟨t, z, hz⟩ := hit
  obtain ⟨v, hv⟩ := h.somewhere
  constructor
  · intro a b hab
    apply base_injective red x
    apply mul_right_cancel₀ hv
    rw [← map_mul, ← map_mul]
    exact congrArg (baseMap red x) (congrFun (congrArg Subtype.val hab) v)
  intro W
  obtain ⟨c, hc⟩ := h.ratio W
  have hs : c * (incl red x (I.val v)).val ∈ S red x := by
    change c * baseMap red x (I.val v) ∈ S red x
    rw [← hc]
    exact (incl red x (W.val v)).property
  let u : S red x := ⟨c, saturated red x (b := incl red x (I.val v)) hv hs⟩
  refine ⟨t (u*z), Subtype.ext (funext fun w => ?_)⟩
  have hw : incl red x (W.val w) = u * incl red x (I.val w) := Subtype.ext (hc w)
  have he : W.val w • z = I.val w • (u*z) := by
    rw [Algebra.smul_def, Algebra.smul_def]
    change incl red x (W.val w) * z = incl red x (I.val w) * (u*z)
    rw [hw, mul_assoc, mul_left_comm]
  have he' := congrArg t he
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hz, mul_one, mul_comm (I.val w)] at he'
  exact he'.symm

variable {C : lieRing red x →+ lieRing red x}
  (hc : FLinear 1 C)
  (hp : ∀ u : lieRing red x →+ lieRing red x, FLinear 1 u →
    ∃! a : lieRing red x, ∀ z, C (a*z) = u z)

include hc hp in
theorem base_order [Algebra.FiniteType K (lieRing red x)]
    (hD : ringKrullDim (lieRing red x) = ↑D) :
    Order (squared C) D ∧ ∃ v : Fin D → lieRing red x, symbol (squared C) D v ≠ 0 := by
  let := coord_domain red x
  obtain ⟨n, ho, v, hv⟩ := top_symbol K (squared_linear hc) (squared_nonzero hc hp)
  obtain ⟨u, hu⟩ := seen red x ((map_ne_zero_iff _ (incl_inj red x)).mpr hv)
  have he := tangent_dim (p := u.eval.comp (baseMap red x)) (x := v) hc ho hu
  have hd := base_smooth red x u
  rw [hD, he] at hd
  have eq : D = n := by exact_mod_cast hd
  subst D
  exact ⟨ho, v, hv⟩

include hc hp in
theorem base_vector [Algebra.FiniteType K (lieRing red x)] (d : F.Data) {e : ℤ}
    (hd : ∀ c z, squared C (twistB red x c z) = (↑(c^e) : K) • twistB red x c (squared C z))
    (hD : ringKrullDim (lieRing red x) = ↑D)
    (hit : letI := (incl red x).toAlgebra
           ∃ (t : S red x →ₗ[lieRing red x] lieRing red x) (z : S red x), t z = 1) :
    ∃ I : poly K (Fin D) (lieRing red x), I.val = symbol (squared C) D ∧
      Function.Bijective (fun b : lieRing red x => b • I) ∧
      (∀ (g : G.Point K) v, I.val ((baseAction red x).act g ∘ v) =
        (baseAction red x).act g (I.val v)) ∧
      ∀ (c : Kˣ) v, I.val (twistB red x c ∘ v) =
        (↑(c^e) : K) • twistB red x c (I.val v) := by
  let := coord_domain red x
  have hinv : ∀ g z, squared C ((baseAction red x).act g z) =
      (baseAction red x).act g (squared C z) := by
    refine invariant_operator (baseAction red x) hc hp (twist_act red x) ?_ hd ?_
    · intro b hb
      obtain ⟨a, ha⟩ := ordinaryConnected red x (incl red x b) (by
        intro c
        rw [twistB_incl, hb, zpow_zero, Units.val_one, one_smul])
      exact ⟨a, incl_inj red x (by rw [AlgHom.commutes, ha])⟩
    intro χ hχ
    refine (d.adjoint_characters red).1 χ fun g hg => hχ g fun b => incl_inj red x ?_
    rw [← incl_act, central_trivial red x g hg]
  obtain ⟨ho, hn⟩ := base_order red x hc hp hD
  let I := vector K (squared_linear hc) ho
  have hg (g : G.Point K) (v : Fin D → lieRing red x) :
      I.val ((baseAction red x).act g ∘ v) = (baseAction red x).act g (I.val v) := by
    have h := move_symbol ((baseAction red x).act g) (T := squared C) (t := 1)
      (fun z => (hinv g z).trans (one_smul K _).symm) v
    rw [one_smul] at h
    exact h
  exact ⟨I, rfl, base_spans red x (base_frame red x hD hn hg) hit, hg,
    fun c v => move_symbol (twistB red x c).toAlgHom (T := squared C) (hd c) v⟩

#print axioms base_spans
#print axioms base_order
#print axioms base_vector

end CanonicalOrbit.ChoiceBridge
end
