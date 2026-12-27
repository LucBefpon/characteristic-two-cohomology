import PhaseTwo.ManuscriptPicardDense

/-!
# Picard descent on full reduced unipotent varieties

The ground field has any positive characteristic and need not be perfect.
The structural hypotheses on the covering group are listed separately.
No descent, flatness or Picard assertion is assumed for the varieties.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

/-- The group on the right consists exactly of characters natural on
all commutative test algebras, including nonreduced ones. -/
def characters (N : AffineGroup K C) : Characters N ≃ N.NaturalCharacter where
  toFun χ := (character_group χ).functorial
  invFun := ofCharacter
  left_inv χ := charExt rfl
  right_inv χ := by
    have h : (character_group (ofCharacter χ)).functorial.hom = χ.hom := by
      funext R _ _
      exact MonoidHom.ext fun z => Units.ext (ofCharacter_apply χ z)
    have he : ∀ ψ ψ' : N.NaturalCharacter, ψ.hom = ψ'.hom → ψ = ψ' := by
      rintro ⟨m,n⟩ ⟨m',n'⟩ he
      change m = m' at he
      subst m'
      rfl
    exact he _ _ h

theorem characters_mul (u v : Characters N) (z : N.Point T) :
    (characters N (u*v)).hom T z = (characters N u).hom T z * (characters N v).hom T z :=
  Units.ext (map_mul z.eval u.val.val v.val.val)

namespace Cover

open OrbitOpen Rep

variable [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    [IsAlgClosed L] (h : Cover π)

omit [Algebra.FiniteType K B] in
theorem onto (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] (p : ℕ) [Fact p.Prime]
    [CharP K p] (h : Cover π) (y : Coord p G →ₐ[K] L) :
    ∃ x : Coord p H →ₐ[K] L, x.comp (pull p π) = y := by
  obtain ⟨x,hx,he⟩ := h.lift (point_power y)
  exact ⟨toPoint hx.on,point_injective (by rw [point_pull,point_toPoint,he])⟩

variable [IsDomain (L ⊗[K] Coord p H)]

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] [IsAlgClosed L] in
include h in
theorem base_domain : IsDomain (L ⊗[K] Coord p G) :=
  Function.Injective.isDomain _ (extension_inj L (h.pull_injective p))

theorem extension_flat (s : Preserves p (inclusion π h.finite)) :
    Fppf (extensionMap L (pull p π)).toRingHom := by
  let := h.base_domain (p := p) (L := L)
  exact Action.extension_fppf (h.pull_injective p) (h.pull_finite p)
    (h.over s) (h.fibers s) (s.free (inclusion_closed h.finite)) (h.onto L p)

include L in
theorem flat (s : Preserves p (inclusion π h.finite)) : Fppf (pull p π).toRingHom := by
  let := h.base_domain (p := p) (L := L)
  exact Action.fppf (h.pull_injective p) (h.pull_finite p)
    (h.over s) (h.fibers s) (s.free (inclusion_closed h.finite)) (h.onto L p)

/-- The torsor assertion on the actual reduced varieties. -/
theorem torsor [IsReduced (L ⊗[K] B)] (hp : Paths (H.extendField L))
    (he : TraceCut p (H.extendField L)) :
    Fppf (pull p π).toRingHom ∧ Preserves p (inclusion π h.finite) ∧
    ∀ (T : Type) [CommRing T] [Algebra K T] (x y : H.Point T), On p x → On p y →
      π.point x = π.point y →
        ∃! z : (connected π h.finite).scheme.Point T, (inclusion π h.finite).point z * x = y :=
  ⟨h.flat (L := L) (h.preserves hp he),h.preserves hp he,h.unique_difference⟩

variable [IsIntegrallyClosed (L ⊗[K] Coord p H)]

theorem base_normal (s : Preserves p (inclusion π h.finite)) :
    IsIntegrallyClosed (L ⊗[K] Coord p G) := by
  let := h.base_domain (p := p) (L := L)
  exact normal_of_faithful (h.extension_flat (L := L) s).ff

/-- Explicit isomorphism via the weight of an upstairs trivialization. -/
theorem classify [IsReduced (L ⊗[K] B)] (hp : Paths (H.extendField L))
    (he : TraceCut p (H.extendField L)) (hd : DenseClass p H L)
    (hs : Springer K (Coord p H)) :
    ∃ (_ : IsDomain (Coord p G)) (s : Preserves p (inclusion π h.finite))
      (hq : s.action.Quotient (pull p π))
      (φ : ClassGroup (Coord p G) ≃* Characters (connected π h.finite).scheme),
      ∀ x χ, φ x = χ ↔ (Action.grading hq (identity p H) (hs.units (identity p H))).Classifies x χ := by
  let s := h.preserves hp he
  let := h.base_domain (p := p) (L := L)
  let := h.base_normal (L := L) s
  let := Function.Injective.isDomain _ (up_injective (A := Coord p H) (K := K) L)
  let := Function.Injective.isDomain _ (h.pull_injective p)
  have hq := Action.quotient_of_faithful (h.flat (L := L) s).ff (h.over s) (h.fibers s)
  exact ⟨inferInstance,s,hq,Action.classify (identity p H) hs hq (h.over s) (h.fibers s)
    (s.free (inclusion_closed h.finite)) (h.diagonal_connected L)
    (Path.dense π s h.central_connected hp hd)⟩

end Cover
end PhaseTwo.ManuscriptPicard.Unipotent
