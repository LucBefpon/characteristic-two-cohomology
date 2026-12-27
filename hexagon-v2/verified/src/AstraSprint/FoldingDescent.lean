import AstraSprint.Folding

/-!
# Geometric stabilizer comparison under folding and central descent

These statements concern reduced stabilizers. A closed immersion reflects
the two fixed-point equations. A central isogeny also reflects them for an
involution and a restricted-square-zero vector, despite the possible kernel
of the differential. The latter argument uses the two lifting lemmas in
`CentralImages` and surjectivity on geometric points.
-/
namespace CharTwo.AstraSprint
open CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] {L : AffineGroup K A} {G : AffineGroup K B}

/-- Equivalence of the two stabilizer tests on geometric points. -/
def Matched (y : L.Point K) (x : L.lie) : Prop :=
  ∀ g : L.Point K, g * y * g⁻¹ = y ↔ localAd g x = x

theorem Matched.conjugate {y : L.Point K} {x : L.lie} (z : L.Point K)
    (h : Matched (z * y * z⁻¹) (localAd z x)) : Matched y x := by
  intro g
  have he := h (z * g * z⁻¹)
  have h1 : z * g * z⁻¹ * (z * y * z⁻¹) * (z * g * z⁻¹)⁻¹ = z * (g * y * g⁻¹) * z⁻¹ := by
    group
  have h2 : localAd (z * g * z⁻¹) (localAd z x) = localAd z (localAd g x) := by
    rw [← localAd_mul, inv_mul_cancel_right, localAd_mul]
  rw [h1, h2, mul_right_cancel_iff, mul_left_cancel_iff] at he
  exact he.trans (localAdEquiv z).injective.eq_iff

theorem differential_injective {i : L.Hom G} (hi : i.ClosedImmersion) :
    Function.Injective i.tangent := by
  intro u v huv
  apply Subtype.ext
  apply Dual.ext
  intro a
  obtain ⟨b, rfl⟩ := hi a
  exact congrArg (fun z : G.lie => z.val.lin b) huv

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

/-- Equality of the two radical ideals in the coordinate algebra. -/
def ReducedMatch (red : L.Reductive) (y : L.Point K) (hy : y^2 = 1)
    (x : L.lie) (hx : L.rsq x = 0) : Prop :=
  ((L.involutionAction red.smooth).schemeStabilizer (involutionEval y hy)).ideal.radical =
    ((L.coneAction red.smooth).schemeStabilizer (coneEval x hx)).ideal.radical

theorem reducedMatch_iff (red : L.Reductive) (y : L.Point K) (hy : y^2 = 1)
    (x : L.lie) (hx : L.rsq x = 0) :
    ReducedMatch red y hy x hx ↔ Matched y x := by
  let Y := L.involutionAction red.smooth
  let X := L.coneAction red.smooth
  let H := Y.stabilizer (involutionEval y hy)
  let J := X.stabilizer (coneEval x hx)
  have ht (g : L.Point K) :
      g ∈ H ↔ g * y * g⁻¹ = y := by
    dsimp only [H, Y]
    rw [← AlgebraAction.schemeStabilizer_field, involution_stabilizer_test]
    rfl
  have hj (g : L.Point K) : g ∈ J ↔ localAd g x = x := by
    dsimp only [J, X]
    rw [← AlgebraAction.schemeStabilizer_field, cone_stabilizer_test]
    have hg : g⁻¹ = base K g⁻¹ := by
      apply Point.ext
      apply AlgHom.ext
      intro a
      exact (Algebra.algebraMap_self_apply ((g⁻¹).eval a)).symm
    have hA : L.adj g⁻¹ (L.scalarLie K x) = L.scalarLie K (localAd g x) := by
      rw [hg, L.adj_base]
      rfl
    rw [hA]
    constructor
    · intro h
      apply Subtype.ext
      apply Dual.ext
      intro a
      exact LinearMap.congr_fun h a
    · intro h
      rw [h]
  unfold ReducedMatch
  rw [AlgebraAction.stabilizer_radical, AlgebraAction.stabilizer_radical]
  change Hull.ideal H = Hull.ideal J ↔ _
  constructor
  · intro h g
    have test (M : Subgroup (L.Point K)) (hc : L.Closed (M : Set (L.Point K))) :
        g ∈ M ↔ ∀ a ∈ Hull.ideal M, g.eval a = 0 :=
      ⟨fun hg _ ha => ha _ hg, fun h0 => hc.test h0⟩
    rw [← ht, ← hj, test H (Y.stabilizer_closed _), test J (X.stabilizer_closed _), h]
  · intro h
    have he : H = J := Subgroup.ext fun g => (ht g).trans ((h g).trans (hj g).symm)
    rw [he]

/-- In a pinned folding, a closed immersion and the images of the marked
point and vector suffice. Ambient conjugacy inside the subgroup is unnecessary. -/
theorem Matched.of_closed_immersion {i : L.Hom G} (hi : i.ClosedImmersion)
    (red : L.Reductive) {y : L.Point K} {x : L.lie}
    (h : Matched (i.point y) (i.tangent x)) : Matched y x := by
  intro g
  have hj : Function.Injective (i.point (R := K)) := hi.injective
  rw [← hj.eq_iff, map_mul, map_mul, map_inv, h, i.tangent_localAd red.smooth,
    (differential_injective hi).eq_iff]

/-- The one-sided implication used by the central descent argument only
needs an involutory lift. It requires no condition on the vector. -/
theorem central_fixed {π : L.Hom G} (hπ : CentralIsogeny π) (red : L.Reductive)
    {y : L.Point K} (hy : y^2 = 1) {x : L.lie}
    (h : ∀ g : L.Point K, g * y * g⁻¹ = y → localAd g x = x) :
    ∀ g : G.Point K, g * π.point y * g⁻¹ = π.point y →
      localAd g (π.tangent x) = π.tangent x := by
  intro g hg
  obtain ⟨u, rfl⟩ := hπ.point_surjective g
  rw [π.tangent_localAd red.smooth, h u (hπ.stabilizer_involution_lift red hy hg)]

/-- For square-zero vectors, the full pair of stabilizer tests transfers
both ways across a central isogeny. -/
theorem central_matched_iff {π : L.Hom G} (hπ : CentralIsogeny π) (red : L.Reductive)
    {y : L.Point K} (hy : y^2 = 1) {x : L.lie} (hx : L.rsq x = 0) :
    Matched (π.point y) (π.tangent x) ↔ Matched y x := by
  have eq (g : L.Point K) :
      (π.point g * π.point y * (π.point g)⁻¹ = π.point y ↔
        localAd (π.point g) (π.tangent x) = π.tangent x) ↔
      (g * y * g⁻¹ = y ↔ localAd g x = x) := by
    have H : π.point g * π.point y * (π.point g)⁻¹ = π.point y ↔ g * y * g⁻¹ = y := by
      refine ⟨hπ.stabilizer_involution_lift red hy, fun hg => ?_⟩
      rw [← map_inv, ← map_mul, ← map_mul, hg]
    have J : localAd (π.point g) (π.tangent x) = π.tangent x ↔ localAd g x = x := by
      refine ⟨hπ.stabilizer_nilpotent_lift red hx, fun hg => ?_⟩
      rw [π.tangent_localAd red.smooth, hg]
    rw [H, J]
  constructor
  · exact fun h g => (eq g).mp (h (π.point g))
  · intro h g
    obtain ⟨u, rfl⟩ := hπ.point_surjective g
    exact (eq u).mpr (h u)

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem square_zero_image (i : L.Hom G) (x : L.lie) (hx : L.rsq x = 0) :
    G.rsq (i.tangent x) = 0 := by
  have h : i.tangent (L.rsq x) = G.rsq (i.tangent x) := i.tangent_sq x
  rw [← h, hx, map_zero]

variable [Algebra.FiniteType K B]

theorem reduced_immersion {i : L.Hom G} (hi : i.ClosedImmersion)
    (red : L.Reductive) (redG : G.Reductive) (y : L.Point K) (hy : y^2 = 1)
    (x : L.lie) (hx : L.rsq x = 0)
    (h : ReducedMatch redG (i.point y) (by rw [← map_pow, hy, map_one])
      (i.tangent x) (square_zero_image i x hx)) :
    ReducedMatch red y hy x hx :=
  (reducedMatch_iff red y hy x hx).mpr
    (Matched.of_closed_immersion hi red ((reducedMatch_iff redG _ _ _ _).mp h))

theorem reduced_central_iff {π : L.Hom G} (hπ : CentralIsogeny π)
    (red : L.Reductive) (redG : G.Reductive) (y : L.Point K) (hy : y^2 = 1)
    (x : L.lie) (hx : L.rsq x = 0) :
    ReducedMatch redG (π.point y) (by rw [← map_pow, hy, map_one])
      (π.tangent x) (square_zero_image π x hx) ↔ ReducedMatch red y hy x hx := by
  rw [reducedMatch_iff, reducedMatch_iff]
  exact central_matched_iff hπ red hy hx

end
end CharTwo.AstraSprint

#print axioms CharTwo.AstraSprint.reducedMatch_iff
#print axioms CharTwo.AstraSprint.reduced_immersion
#print axioms CharTwo.AstraSprint.central_fixed
#print axioms CharTwo.AstraSprint.reduced_central_iff
