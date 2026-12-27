import PhaseTwo.ManuscriptStabilizerCoset

/-!
# Test-algebra characterization of the normalized orbit ring

Right multiplication uses the full scheme-theoretic centralizer in this
criterion. The descent implication tests the tensor square of the two
fraction fields and therefore also sees inseparability.
-/
namespace PhaseTwo.ManuscriptStabilizer
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.ManuscriptOrdinary
open Algebra.TensorProduct _root_.PhaseTwo.DefectGood
open CharTwo.OrbitOpen
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P}

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

theorem invariant (red : G.Reductive) (x : Null G) (a : A) :
    a ∈ orbit_normal red x ↔
    ∀ (R : Type) [CommRing R] [Algebra K R] (z : G.Point R),
      z * base R (expPoint red x).val = base R (expPoint red x).val * z →
      ∀ y : G.Point R, (y*z).eval a = y.eval a := by
  let := red.domain
  rw [fractions red x a]
  let t := expPoint red x
  constructor
  · rintro ⟨b,c,hc,h⟩ R _ _ z hz y
    apply on_cosets (G.involutionAction red.smooth) (atE red x) a b c hc h z _ y
    apply (involution_stabilizer_test t.val t.property red.smooth z).mpr
    rw [show z * base R t.val = _ from hz,mul_inv_cancel_right]
  intro h
  let q := group_model red x
  let p := (groupAction red x).orbitAt (groupPoint red x)
  have comp (b : G.Involutions) : p (groupRes red x b) = groupPull red x b :=
    pulled red x b
  have he : ∀ {R : Type} [CommRing R] [Algebra K R] (u v : A →ₐ[K] R),
      u.comp p = v.comp p → u a = v a := by
    intro R _ _ u v hov
    let g : G.Point R := ⟨u⟩
    let k : G.Point R := ⟨v⟩
    have hd : g.eval.comp (groupPull red x) = k.eval.comp (groupPull red x) := by
      apply AlgHom.ext
      intro b
      rw [AlgHom.comp_apply,AlgHom.comp_apply,← comp]
      exact DFunLike.congr_fun hov (groupRes red x b)
    have hj := (G.involutionAction red.smooth).fiber_schemeStabilizer (atE red x) g k hd
    have hz := (involution_stabilizer_test t.val t.property red.smooth (g⁻¹*k)).mp hj
    have hh := h R (g⁻¹*k) ((mul_inv_eq_iff_eq_mul).mp hz) g
    rw [mul_inv_cancel_left] at hh
    exact hh.symm
  obtain ⟨b,c,hc,hbc⟩ := Fiber.descend_exact p q.inj a he
  obtain ⟨b,rfl⟩ := q.onto b
  obtain ⟨c,rfl⟩ := q.onto c
  exact ⟨b,c,mt (groupRes_zero red x c).mpr hc,by rw [← comp,← comp];exact hbc⟩

end
end PhaseTwo.ManuscriptStabilizer
