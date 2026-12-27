import CharTwo.BarTruncatedRank
import CharTwo.CoverAction

/-!
# The pointed fiber of the reduced-stabilizer cover

For the map from the orbit algebra to the functions on the covering
orbit, restriction of tangent vectors contains the entire original
orbit differential. Its rank bounds the tangent space in every
pointed presentation of the fiber.
-/

namespace CharTwo.AffineGroup.AlgebraAction.OrbitRow
open CharTwo.Stabilizer
noncomputable section
set_option autoImplicit false

variable {K A B C H : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [CommRing H] [Algebra K H]
    {G : AffineGroup K A} {Y : G.AlgebraAction B} {y : B →ₐ[K] K}
    {f : C →ₐ[K] Y.firstInvariants} {F : G.Flag} {D : ℕ}
    (h : Y.OrbitRow y f F D) [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (s : G.Smooth)

theorem restrict_cover_differential (v : G.lie) :
    Truncated.restrict h.upper ((Y.coverAction y s).orbitDifferential (Y.coverPoint y) v) =
      Y.orbitDifferential y v := by
  apply LinearMap.ext
  intro b
  rw [Truncated.restrict_apply, orbitDifferential_inverse, orbitDifferential_inverse,
    Y.cover_orbit]
  rfl

include s in
theorem cover_differential_image :
    ∀ d ∈ (Y.orbitDifferential y).range,
      ∃ v ∈ Truncated.tangents (Y.coverPoint y), Truncated.restrict h.upper v = d := by
  rintro d ⟨v, rfl⟩
  exact ⟨_, (Y.coverAction y s).orbitDifferential_mul (Y.coverPoint y) v,
    h.restrict_cover_differential s v⟩

include s in
theorem fiber_square_zero (β : Y.reducedRight y →ₐ[K] H) (ε : H →ₐ[K] K)
    (hβ : Function.Surjective β) (hb : ∀ b, β (h.upper b) = algebraMap K H (y b)) :
    ∀ x, ε x = 0 → x ^ 2 = 0 :=
  Truncated.square_zero h.upper β ε hβ (fun b => ⟨y b, hb b⟩) (h.upper_squares s)

variable [IsDomain A] [Algebra.FiniteType K B] {e : ℕ}
    (hr : Module.finrank K (Y.orbitDifferential y).range + e = D)
    (β : Y.reducedRight y →ₐ[K] H) (ε : H →ₐ[K] K)
    (hβ : Function.Surjective β) (hb : ∀ b, β (h.upper b) = algebraMap K H (y b))
    (hε : ε.comp β = Y.coverPoint y)

include h s hr hβ hb hε

theorem fiber_tangent_bound : Module.finrank K (Truncated.tangents ε) ≤ e := by
  let := h.right_finiteType s
  obtain ⟨t, _, ht, hx⟩ := tangent_test_of_dense (Y.cover_dense y s) h.right_dimension
  obtain ⟨hfin, hdim⟩ := Truncated.tangent_bound hx
  have hle := Truncated.fiber_bound h.upper β ε (Y.coverPoint y) hβ
    (fun b => ⟨y b, hb b⟩) hε _ (h.cover_differential_image s)
  exact Nat.le_of_add_le_add_left ((hle.trans (hdim.trans ht)).trans hr.ge)

/-- At the expected length the pointed fiber is the literal algebra of
e variables modulo their individual squares. -/
theorem fiber_classify (hl : Module.finrank K H = 2 ^ e) :
    ∃ u : Truncated.Model K e ≃ₐ[K] H, ε.comp u.toAlgHom = Truncated.origin K e := by
  have : Module.Finite K H := Module.finite_of_finrank_pos (R := K) (M := H)
    (by rw [hl]; exact pow_pos (by decide) _)
  exact Truncated.classify ε hl (h.fiber_square_zero s β ε hβ hb)
    (h.fiber_tangent_bound s hr β ε hβ hb hε)

theorem fiber_tangent_rank (hl : Module.finrank K H = 2 ^ e) :
    Module.finrank K (Truncated.tangents ε) = e := by
  have : Module.Finite K H := Module.finite_of_finrank_pos (R := K) (M := H)
    (by rw [hl]; exact pow_pos (by decide) _)
  exact Truncated.tangent_rank ε (h.fiber_square_zero s β ε hβ hb) hl
    (h.fiber_tangent_bound s hr β ε hβ hb hε)

end
end CharTwo.AffineGroup.AlgebraAction.OrbitRow
