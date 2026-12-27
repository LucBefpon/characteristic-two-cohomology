import CharTwo.SymbolCanonicalScheme
import CharTwo.SymbolCanonicalSections
import CharTwo.VertexRationalExact

/-!
# Scheme fixed generators without a rational point density hypothesis

Each homogeneous piece has a unique coaction intertwining its inverse
multiplication map with the coaction on the algebra. The zero-degree
multiplier is the unit, so the generator is fixed over all test rings.
-/

noncomputable section
namespace PhaseTwo.CanonicalField
open CharTwo CharTwo.AffineGroup CharTwo.Canonical
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {U : IndexedAlgebra K R ℤ} {X : G.AlgebraAction R}
    {D : ℕ} {p i j : ℤ} {w : Omega U D p}

theorem tensor_injective {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (f : M →ₗ[K] N) (hf : Function.Injective f) :
    Function.Injective (TensorProduct.map f (LinearMap.id (R := K) (M := A))) := by
  intro s t h
  apply Bar.FiniteGroup.slice_ext_right
  intro u
  apply hf
  rw [← Bar.FiniteGroup.slice_map,← Bar.FiniteGroup.slice_map,h]

def decode (hw : Generates w) (e : i+p = j) : Omega U D j →ₗ[K] R :=
  (U.space i).subtype.comp (hw.equivTo i j e).symm.toLinearMap

theorem decode_injective (hw : Generates w) (e : i+p = j) : Function.Injective (decode hw e) :=
  Subtype.val_injective.comp (hw.equivTo i j e).symm.injective

theorem decode_generator (hw : Generates w) : decode hw (zero_add p) w = 1 := by
  let a : U.space 0 := ⟨1,U.one⟩
  have h : hw.equivTo 0 p (zero_add p) a = w := by
    rw [Generates.equivTo_apply]
    exact omegaMul_unit w
  have he : (hw.equivTo 0 p (zero_add p)).symm w = a :=
    (hw.equivTo 0 p (zero_add p)).symm_apply_eq.mpr h.symm
  exact congrArg Subtype.val he

theorem rational_piece (h : Graded U X) (hw : Generates w)
    (hg : ∀ g, h.omegaAction D p g w = w) (e : i+p = j)
    (hs : ∀ (u : G.Dual) (a : U.space i), X.rep.action u a.val ∈ U.space i) :
    ∃! Y : G.Representation (Omega U D j),
      (∀ g x, Y.onPoints g x = h.omegaAction D j g x) ∧ Y.Intertwines X.rep (decode hw e) := by
  subst j
  obtain ⟨Y,hY,hc⟩ := h.realize (h.omegaAction D (i+p)) (hw.equiv i)
    (fun g a => by
      change h.omegaAction D (i+p) g (omegaMul a w) = omegaMul _ w
      rw [Graded.omegaAction_scale,hg]) hs
  refine ⟨Y,⟨hY,hc⟩,fun Z hZ => ?_⟩
  apply Bar.FiniteGroup.Comodule.ext
  intro z
  apply tensor_injective (decode hw (i := i) rfl) (decode_injective hw rfl)
  have hY' : Y.Intertwines X.rep (decode hw (i := i) rfl) := hc
  exact (hZ.2 z).symm.trans (hY' z)

theorem coact_generator (hw : Generates w) {Y : G.Representation (Omega U D p)}
    (h : Y.Intertwines X.rep (decode hw (zero_add p))) :
    Y.coact w = w ⊗ₜ[K] (1 : A) := by
  apply tensor_injective (decode hw (zero_add p)) (decode_injective hw _)
  rw [← h,TensorProduct.map_tmul,decode_generator]
  exact map_one X.ρ

theorem rational_shift {h : Graded U X} (fixed : h.FixedGenerator D p)
    (hf : ∀ i, Module.Finite K (U.space i))
    (hs : ∀ i (u : G.Dual) (a : U.space i), X.rep.action u a.val ∈ U.space i) :
    h.RationalShift D p := by
  obtain ⟨w,hw,hg⟩ := fixed
  obtain ⟨Y,⟨hY,he⟩,_⟩ := rational_piece h hw hg (zero_add p) (hs 0)
  have hc := coact_generator hw he
  refine ⟨w,hw,Y,hY,hc,?_,fun i => ?_⟩
  · intro S _ _ g
    rw [Representation.onTest_tmul,hc,Representation.specialize_tmul,one_smul,
      show g.eval.toLinearMap 1 = 1 from map_one g.eval]
  let := hf i
  obtain ⟨Z,⟨hZ,hz⟩,_⟩ := rational_piece h hw hg (i := i) rfl (hs i)
  exact ⟨Module.Finite.equiv (hw.equiv i),Z,hZ,(Representation.intertwines_test _ _ _).mp hz⟩

end PhaseTwo.CanonicalField
