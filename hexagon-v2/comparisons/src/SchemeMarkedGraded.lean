import SchemeMarkedLocal

/-!
# The full cone comparison on local rings, with its specified degree-one map

We transport the given affine comparison, including its linear part, along
localization. The square on initial forms records which maps are used.
-/
namespace SchemeMarked
noncomputable section

open CharTwo.Symbol PhaseTwo.Multiplicity PhaseTwo.Cone
open PhaseTwo.Manuscript.Local PhaseTwo.Manuscript.Local.Germ
open IsLocalRing
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S]

/-- Use the existing jet theorem with specified presentations of both ideals. -/
private theorem graded_bijective {I : Ideal R} {J : Ideal S}
    (f : R →ₐ[K] S) (y : S →ₐ[K] K) (h : JetAt f y)
    (hI : RingHom.ker (y.comp f) = I) (hJ : RingHom.ker y = J)
    (hf : ∀ n a, a ∈ adic I n → f a ∈ adic J n) :
    Function.Bijective (mapGrAlg (W := adic I) (V := adic J) f hf) := by
  subst I J
  exact h.gradedEquiv.bijective

variable (x : R →ₐ[K] K) (y : S →ₐ[K] K)

def coneAt :
    Tangent (RingHom.ker x) ≃ₐ[K] Tangent (maximalIdeal (Stalk x)) :=
  AlgEquiv.ofBijective _ (graded_bijective (η x) (Germ.eval x) (Formal.localArrow x).jet
    (congrArg (fun p : R →ₐ[K] K => RingHom.ker p) (Formal.localArrow x).point)
    (eval_ker x) (fun n a => (eta_power x n a).mpr))

theorem coneAt_term {q : ℕ} {a : R} (ha : a ∈ adic (RingHom.ker x) q) :
    coneAt x (term (adic (RingHom.ker x)) q a ha) =
      term (adic (maximalIdeal (Stalk x))) q (η x a) ((eta_power x q a).mpr ha) :=
  mapGrAlg_term (W := adic (RingHom.ker x)) (V := adic (maximalIdeal (Stalk x)))
    (η x) (fun n b => (eta_power x n b).mpr) ha

theorem coneAt_graded : Preserves (coneAt x).toAlgHom := by
  intro q z hz
  obtain ⟨a, ha, rfl⟩ := mem_piece.mp hz
  exact mem_piece.mpr ⟨_, _, (coneAt_term x ha).symm⟩

theorem coneAt_class (z : (RingHom.ker x).Cotangent) :
    coneAt x (cotangentPiece K _ z).val =
      (cotangentPiece K _ (localCotangent x z)).val := by
  obtain ⟨a, rfl⟩ := (RingHom.ker x).toCotangent_surjective z
  rw [localCotangent_class, cotangentPiece_class, cotangentPiece_class, coneAt_term]

theorem coneAt_first (z : piece K (RingHom.ker x) 1) :
    coneAt x z.val = (cotangentPiece K _ (localFirst x z)).val := by
  obtain ⟨a, rfl⟩ := (cotangentPiece K (RingHom.ker x)).surjective z
  rw [localFirst, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, coneAt_class]

variable {x y}

/-- Conjugation by the actual localization maps. -/
def localized (u : Tangent (RingHom.ker x) →ₐ[K] Tangent (RingHom.ker y)) :
    Tangent (maximalIdeal (Stalk x)) →ₐ[K] Tangent (maximalIdeal (Stalk y)) :=
  (coneAt y).toAlgHom.comp (u.comp (coneAt x).symm.toAlgHom)

variable {u : Tangent (RingHom.ker x) →ₐ[K] Tangent (RingHom.ker y)}

theorem localized_square (a : Tangent (RingHom.ker x)) :
    localized u (coneAt x a) = coneAt y (u a) := by
  change coneAt y (u ((coneAt x).symm (coneAt x a))) = _
  rw [AlgEquiv.symm_apply_apply]

theorem localized_comparison (h : Comparison u) : Comparison (localized u) := by
  have := h.reduced
  refine ⟨(coneAt_graded y).comp (h.graded.comp (coneAt_graded x).symm),
    (coneAt y).surjective.comp (h.surjective.comp (coneAt x).symm.surjective),
    isReduced_of_injective (coneAt y).symm (coneAt y).symm.injective, ?_⟩
  intro z hz
  obtain ⟨a, rfl⟩ := (coneAt x).surjective z
  rw [localized_square, map_eq_zero_iff _ (coneAt y).injective] at hz
  rw [← map_pow, h.kernel a hz, map_zero]

/-- This is the cotangent isomorphism coming from the supplied cone map.
No pointed map of the two closures themselves is postulated. -/
def comparisonLinear (h : Comparison u) (hb : Function.Bijective (h.onPiece 1)) :
    CotangentSpace (Stalk x) ≃ₗ[K] CotangentSpace (Stalk y) :=
  (localFirst x).symm.trans ((LinearEquiv.ofBijective _ hb).trans (localFirst y))

theorem localized_first (h : Comparison u) (hb : Function.Bijective (h.onPiece 1))
    (z : CotangentSpace (Stalk x)) :
    (localized_comparison h).onPiece 1 (cotangentPiece K _ z) =
      cotangentPiece K _ (comparisonLinear h hb z) := by
  obtain ⟨b, rfl⟩ := (localFirst x).surjective z
  apply Subtype.ext
  change localized u (cotangentPiece K _ (localFirst x b)).val = _
  rw [← coneAt_first, localized_square, comparisonLinear, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  exact coneAt_first y (h.onPiece 1 b)

theorem localized_linear (h : Comparison u) (hb : Function.Bijective (h.onPiece 1)) :
    Function.Bijective ((localized_comparison h).onPiece 1) := by
  let e := (cotangentPiece K (maximalIdeal (Stalk x))).symm.trans
    ((comparisonLinear h hb).trans (cotangentPiece K (maximalIdeal (Stalk y))))
  have he : (localized_comparison h).onPiece 1 = e.toLinearMap := by
    apply LinearMap.ext
    intro z
    obtain ⟨b, rfl⟩ := (cotangentPiece K (maximalIdeal (Stalk x))).surjective z
    rw [localized_first h hb]
    change _ = cotangentPiece K _ (comparisonLinear h hb
      ((cotangentPiece K _).symm (cotangentPiece K _ b)))
    rw [LinearEquiv.symm_apply_apply]
  rw [he]
  exact e.bijective

/-- Compatibility with the local map of a pointed affine morphism in every degree. -/
theorem localized_morphism (f : R →ₐ[K] S) (y : S →ₐ[K] K) :
    localized (gradedArrow (f := f) (y := y) rfl) =
      mapGrAlg (W := adic (maximalIdeal (Stalk (y.comp f))))
        (V := adic (maximalIdeal (Stalk y))) (germMap f (q := y) rfl)
        (fun _ _ ha => CharTwo.Symbol.map_pow_mem (germMap f (q := y) rfl).toRingHom
          (fun _ h => map_le f y h) ha) := by
  apply AlgHom.ext
  intro z
  obtain ⟨a, rfl⟩ := (coneAt (y.comp f)).surjective z
  rw [localized_square]
  induction a using gr_induction _ with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | hom q a ha =>
    rw [gradedArrow_term, coneAt_term, coneAt_term, mapGrAlg_term]
    exact term_congr _ (germMap_base f rfl a).symm

end
end SchemeMarked

#print axioms SchemeMarked.coneAt
#print axioms SchemeMarked.coneAt_class
#print axioms SchemeMarked.localized_comparison
#print axioms SchemeMarked.localized_first
#print axioms SchemeMarked.localized_linear
#print axioms SchemeMarked.localized_morphism
