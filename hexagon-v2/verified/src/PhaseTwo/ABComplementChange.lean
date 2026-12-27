import PhaseTwo.ABComplementPath

/-! # Change of parameters and universal fixed values -/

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
variable {ρ : (splitTorus K 1).Hom G}


variable {U : Type} [CommRing U] [Algebra K U]

def change (f : R →ₐ[K] S) (p : S[X]) := atValue (CAlgHom.comp f) p

theorem change_base (f : R →ₐ[K] S) (p : S[X]) (e : S[X] →ₐ[K] U) :
    (e.comp (change f p)).comp CAlgHom = (e.comp CAlgHom).comp f := by
  apply AlgHom.ext
  intro r
  exact congrArg e (value_C (CAlgHom.comp f) p r)

theorem change_X (f : R →ₐ[K] S) (p : S[X]) (e : S[X] →ₐ[K] U) :
    (e.comp (change f p)) X = e p := congrArg e (value_X _ _)

theorem LimitOver.extend (h : LimitOver ρ w w') (f : R →ₐ[K] S) :
    LimitOver ρ (Point.extend f w) (Point.extend f w') := by
  obtain ⟨p,hp⟩ := h
  refine ⟨Point.extend (change f X) p,?_⟩
  intro U _ _ e
  let d := e.comp (change f X)
  have hd := change_X f X e
  have hx : Point.extend e (Point.extend (change f X) p) = Point.extend d p := rfl
  rw [hx]
  constructor
  · intro he
    rw [(hp d).1 (hd.trans he),change_base]
    rfl
  intro z he
  rw [(hp d).2 z (hd.trans he),change_base]
  rfl

theorem LimitOver.translate (h : LimitOver ρ w w') (z : Rˣ) :
    LimitOver ρ w (start ρ z w') := by
  obtain ⟨p,hp⟩ := h
  let g := change (AlgHom.id K R) (C (↑z⁻¹ : R) * X)
  let c : R →ₐ[K] R[X] := CAlgHom
  refine ⟨start ρ (Units.map c.toRingHom.toMonoidHom z) (Point.extend g p),?_⟩
  intro S _ _ e
  let f := e.comp c
  let t := Units.map f.toRingHom.toMonoidHom z
  have hd : (e.comp g) X = (↑t⁻¹ : S) * e X := by
    rw [show g = _ from rfl,change_X,map_mul]
    exact congrArg (fun u : Sˣ => (u : S) * e X) (map_inv (Units.map f.toRingHom.toMonoidHom) z)
  have hc : (e.comp g).comp CAlgHom = f := change_base _ _ _
  rw [extend_start]
  change (e X = 0 → start ρ t (Point.extend (e.comp g) p) = Point.extend f (start ρ z w')) ∧
    ∀ s : Sˣ, e X = s → start ρ t (Point.extend (e.comp g) p) =
      start ρ s (Point.extend f w)
  constructor
  · intro he
    have hz : (e.comp g) X = 0 := by rw [hd,he,mul_zero]
    rw [(hp _).1 hz,hc,extend_start]
  intro s he
  have hz : (e.comp g) X = (↑(t⁻¹*s) : S) := by rw [hd,he];rfl
  rw [(hp _).2 (t⁻¹*s) hz,hc,← start_mul,mul_inv_cancel_left]

/-- A scheme limit is fixed by all points of the cocharacter, also
after arbitrary extensions of the test algebra. -/
theorem LimitOver.fixed (h : LimitOver ρ w w') : ABReview.Centralizes ρ w' := by
  intro S _ _ f t
  obtain ⟨z,rfl⟩ := parameter_onto K S t
  have he := ((h.extend f).translate z).unique (h.extend f)
  rw [start,MulAut.conj_apply,mul_inv_eq_iff_eq_mul] at he
  exact he

end
end PhaseTwo.ABComplement
