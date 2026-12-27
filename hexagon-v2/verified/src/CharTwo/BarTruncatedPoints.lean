import CharTwo.BarTruncatedModel

/-!
# The pointed scheme on arbitrary test algebras

The functor of points of the truncated polynomial model is the set of
tuples of square-zero elements. The zero tuple is the specified origin.
No addition or other group law is put on the fiber.
-/

namespace CharTwo.Truncated
noncomputable section
set_option autoImplicit false

variable {K H R S : Type} [Field K] [CommRing H] [Algebra K H] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] {e : ℕ}

abbrev Tuple (R : Type) [CommRing R] (e : ℕ) := {x : Fin e → R // ∀ i, x i ^ 2 = 0}

def zeroTuple (R : Type) [CommRing R] (e : ℕ) : Tuple R e :=
  ⟨fun _ => 0, fun _ => by rw [pow_two, zero_mul]⟩

def mapTuple (p : R →ₐ[K] S) (x : Tuple R e) : Tuple S e :=
  ⟨p ∘ x.val, fun i => by rw [Function.comp_apply, ← map_pow, x.property, map_zero]⟩

/-- Test points, including those over rings with nilpotents. -/
def points (K : Type) [Field K] (e : ℕ) (R : Type) [CommRing R] [Algebra K R] :
    (Model K e →ₐ[K] R) ≃ Tuple R e where
  toFun p := ⟨fun i => p (coordinate K e i), fun i => by rw [← map_pow, coordinate_sq, map_zero]⟩
  invFun x := evaluate x.property
  left_inv p := ext (fun i => evaluate_coordinate _ i)
  right_inv x := Subtype.ext (funext fun i => evaluate_coordinate _ i)

theorem points_natural (p : R →ₐ[K] S) (z : Model K e →ₐ[K] R) :
    points K e S (p.comp z) = mapTuple p (points K e R z) := rfl

theorem points_origin :
    points K e R ((Algebra.ofId K R).comp (origin K e)) = zeroTuple R e := by
  apply Subtype.ext
  funext i
  change algebraMap K R (origin K e (coordinate K e i)) = 0
  rw [origin_coordinate, map_zero]

def pullback (u : Model K e ≃ₐ[K] H) (R : Type) [CommRing R] [Algebra K R] :
    (H →ₐ[K] R) ≃ (Model K e →ₐ[K] R) where
  toFun z := z.comp u.toAlgHom
  invFun z := z.comp u.symm.toAlgHom
  left_inv z := by
    apply AlgHom.ext
    intro x
    change z (u (u.symm x)) = z x
    rw [u.apply_symm_apply]
  right_inv z := by
    apply AlgHom.ext
    intro x
    change z (u.symm (u x)) = z x
    rw [u.symm_apply_apply]

/-- The equivalence induced by any pointed algebra isomorphism. -/
def fiberPoints (u : Model K e ≃ₐ[K] H) (R : Type) [CommRing R] [Algebra K R] :
    (H →ₐ[K] R) ≃ Tuple R e :=
  (pullback u R).trans (points K e R)

theorem fiberPoints_natural (u : Model K e ≃ₐ[K] H) (p : R →ₐ[K] S) (z : H →ₐ[K] R) :
    fiberPoints u S (p.comp z) = mapTuple p (fiberPoints u R z) := rfl

theorem fiberPoints_origin {u : Model K e ≃ₐ[K] H} {ε : H →ₐ[K] K}
    (hu : ε.comp u.toAlgHom = origin K e) :
    fiberPoints u R ((Algebra.ofId K R).comp ε) = zeroTuple R e := by
  change points K e R ((Algebra.ofId K R).comp (ε.comp u.toAlgHom)) = _
  rw [hu, points_origin]

theorem unique_on_reduced [IsReduced R] {u : Model K e ≃ₐ[K] H} {ε : H →ₐ[K] K}
    (hu : ε.comp u.toAlgHom = origin K e) (z : H →ₐ[K] R) :
    z = (Algebra.ofId K R).comp ε := by
  apply (fiberPoints u R).injective
  rw [fiberPoints_origin hu]
  exact Subtype.ext (funext fun i => IsNilpotent.eq_zero ⟨2, (fiberPoints u R z).property i⟩)

end

end CharTwo.Truncated
