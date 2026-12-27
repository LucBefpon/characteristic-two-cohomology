import EveSpinCoordinates

/-! The actual vector_result flag and normalizer satisfy the entire
SignedImage test, including the mark on nonreduced algebras. -/
noncomputable section
namespace PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
open SO (Space End Index Tail form)
open Clifford
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 155000

open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open _root_.PhaseTwo.Rep
attribute [local instance] special_finite
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {n r : ℕ} {alt : Bool}
  {π : G.Hom (special K n alt)}

open AxisImage
variable {m : ℕ} {J : G.Flag} {d : J.Data} {o : Bool}
  {u : Fin n → CharTwo.Lattice m} {T : G.Torus m}
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart
open _root_.PhaseTwo.DerivedCover
open CharTwo.AffineGroup.Flag
open Direct (exponents)
variable [IsAlgClosed K] [Algebra.FiniteType K A] {g : G.Point K} {w : J.P ≃ₗ[ℤ] J.P}

variable (M : Orthogonal.Vector d n alt)

private theorem vector_mark {k : Fin n} {v : J.Y}
    (hv : ∀ i, pair (M.c.u i) v = if i = k then 2 else 0)
    (hμ : pair M.c.character v = 1)
    (S : Type) [CommRing S] [Algebra K S] (z : Sˣ) (hz : z.val^2 = 1) :
    (along J (-v)).hom S (fun _ => z) = (vectorAxis M).point z.val hz := by
  have hz' : z^2 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz)
  have hi : z⁻¹ = z := inv_eq_of_mul_eq_one_right (by rwa [← sq])
  have he : (fun i => z ^ (-v) i) = (fun i => z ^ v i) := by
    funext i
    rw [Pi.neg_apply,zpow_neg,← inv_zpow,hi]
  rw [along_apply,he,same_mark M.c hv hμ z hz']
  exact congrArg M.spinAxis (Units.ext rfl : z = asUnit z.val hz)

theorem vector_signed_at (E : Identification (vectorAxis M)) (hl : 1 ≤ r)
    (hg : Swaps r (toMatrix ((projection M.red M.family).point g))) (hi : g⁻¹ = g)
    (hw : J.Implements g w.toLinearMap) :
    ∃ (c : J.Y ≃ₗ[ℤ] CharTwo.Lattice n) (k : Fin n) (y : J.Y),
      SignedAt E r J d g w c k y ∧ weights c k = (fun i => -M.c.u i) := by
  let k := Orthogonal.first M.c.size
  obtain ⟨hR,c,hc,hex⟩ := vector_chart M E k
  obtain ⟨v,hv,hμ⟩ := twice_coordinate M.c k
  let y := -v
  have hcy : c y = -unitVector k := by
    apply exponent_injective k
    rw [exponent_axis]
    funext i
    rw [hex,flip_pair,show y = -v from rfl,neg_pair,flip_pair,hv,neg_neg]
  have ground (z : Kˣ) (v : J.Y) (i : Fin n) (b : Bool) :
      (toMatrix ((projection M.red M.family).point (J.T.τ (fun j => z ^ v j)))).mulVec
        (slot K alt i b) =
        (if b then (z ^ exponents k (c v) i)⁻¹ else z ^ exponents k (c v) i).val •
          slot K alt i b := by
    have H := vector_exponents M hex K v z i b
    rw [J.T.splitMap_ground] at H
    exact H
  have ht : k.val < r := hl
  have inv := inverted (vectorAxis M) hg hw ht y (by
    intro z i b
    rw [ground,hcy,exponent_axis]
    by_cases e : i = k <;> simp [squareWeight,e])
  have hs := signed_exponents hg hw (fun v => exponents k (c v))
    (fun v z i b => ground z v i b)
  have on_axis := vector_mark M hv hμ
  have neg := integral_sign y inv
  have hline := whole_line (vectorAxis M) y inv
  have haxis := axis_ideal (vectorAxis M) (along J y) on_axis
  have hk := hline.trans haxis
  refine ⟨c,k,y,⟨hR,rfl,hcy,hg,hi,hw,weyl_of_normalizer M.red d hw hi,
    normalizer_reflections M.red d hw,vector_exponents M hex,hs,
    by rw [hcy,exponent_axis],neg,on_axis,fun S _ _ z => pointwise c hs ht y hcy z,
    fun he => ⟨?_,jet_obstruction c hs (vectorAxis M) ht he y hcy on_axis⟩,
    fun _ _ _ x hx => kernel_lift (vectorAxis M) w y neg on_axis x hx,hline,haxis,hk,
    (lie_iff w (vectorAxis M)).mpr hk,(minus_eq_iff _ w).mpr hk,fun _ _ _ x =>
      scalar_test w E hk x⟩,hc⟩
  rw [(minus_eq_iff _ w).mpr hk (DualRing K)]
  exact (vectorAxis M).killed _

#print axioms vector_signed_at
end PhaseTwo.ManuscriptLate.SpinComparison.EveSpin
end
