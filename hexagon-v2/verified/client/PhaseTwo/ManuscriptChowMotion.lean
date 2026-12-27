import PhaseTwo.ManuscriptChowIntersect

/-!
# The universal translated map and its incidence correspondence
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Algebra.TensorProduct
variable {D : Type} [CommRing D]
    [Algebra F R] [Algebra F D] [Algebra F A] [Algebra F B]

/-- The action on test algebras by right multiplication by a D-valued point. -/
structure Motion (F R D : Type) [Field F] [CommRing R] [CommRing D]
    [Algebra F R] [Algebra F D] where
  act : ∀ {A : Type} [CommRing A] [Algebra F A],
    (R →ₐ[F] A) → (D →ₐ[F] A) → (R →ₐ[F] A)
  rev : ∀ {A : Type} [CommRing A] [Algebra F A],
    (R →ₐ[F] A) → (D →ₐ[F] A) → (R →ₐ[F] A)
  cancel : ∀ {A : Type} [CommRing A] [Algebra F A] (y : R →ₐ[F] A) (s : D →ₐ[F] A),
    act (rev y s) s = y
  inverse : ∀ {A : Type} [CommRing A] [Algebra F A] (y : R →ₐ[F] A) (s : D →ₐ[F] A),
    rev (act y s) s = y
  natural : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra F A] [Algebra F B]
    (f : A →ₐ[F] B) (y : R →ₐ[F] A) (s : D →ₐ[F] A),
    f.comp (act y s) = act (f.comp y) (f.comp s)

namespace Motion
variable (m : Motion F R D)

def translated (z : R →ₐ[F] F) : R →ₐ[F] D :=
  m.act ((Algebra.ofId F D).comp z) (AlgHom.id F D)

def pulled (I : Ideal R) (z : R →ₐ[F] F) : Ideal D := I.map (m.translated z)

def projection (r : R →ₐ[F] A) : R →ₐ[F] (A ⊗[F] D) :=
  m.rev (includeLeft.comp r) includeRight

theorem natural_rev (f : A →ₐ[F] B) (y : R →ₐ[F] A) (s : D →ₐ[F] A) :
    f.comp (m.rev y s) = m.rev (f.comp y) (f.comp s) := by
  have he := m.natural f (m.rev y s) s
  rw [m.cancel] at he
  conv_rhs => rw [he,m.inverse]

theorem over_iff (r : R →ₐ[F] A) (z : R →ₐ[F] F) (q : A ⊗[F] D →ₐ[F] B) :
    Over (m.projection r) z q ↔
      (q.comp includeLeft).comp r = (q.comp includeRight).comp (m.translated z) := by
  have hc' : Over (m.projection r) z q ↔ q.comp (m.projection r) = (Algebra.ofId F B).comp z :=
    ⟨fun h => AlgHom.ext h,fun h x => DFunLike.congr_fun h x⟩
  rw [hc']
  rw [projection,m.natural_rev,translated,m.natural]
  have hc : (q.comp includeRight).comp ((Algebra.ofId F D).comp z) =
      (Algebra.ofId F B).comp z := by
    apply AlgHom.ext
    intro x
    exact (q.comp (includeRight : D →ₐ[F] A ⊗[F] D)).commutes (z x)
  rw [hc]
  let v : R →ₐ[F] B := (q.comp includeLeft).comp r
  let u : D →ₐ[F] B := q.comp includeRight
  let w := (Algebra.ofId F B).comp z
  change m.rev v u = w ↔ v = m.act w u
  constructor
  · intro h
    rw [← h,m.cancel]
  intro h
  rw [h,m.inverse]

theorem inside (U : Subalgebra F A) (x : R →ₐ[F] A) (s : D →ₐ[F] A)
    (hx : ∀ a, x a ∈ U) (hs : ∀ b, s b ∈ U) (a : R) : m.act x s a ∈ U := by
  let x' := x.codRestrict U hx
  let s' := s.codRestrict U hs
  have he : U.val.comp (m.act x' s') = m.act x s := m.natural U.val x' s'
  rw [← he]
  exact (m.act x' s' a).property

end Motion

end
end PhaseTwo.ManuscriptChow
