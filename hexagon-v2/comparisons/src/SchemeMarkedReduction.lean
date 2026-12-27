import SchemeMarkedTransfer

/-!
# The specific local cone map in the descent square

Compute its effect on every initial form, hence on the embedded linear
coordinates. This identifies a particular homogeneous reduction at the
vertices without choosing any of the existential local comparisons.
-/
namespace SchemeMarked
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.Extension.TangentAndRees
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open PhaseTwo.Orbit PhaseTwo.Span PhaseTwo.Multiplicity PhaseTwo.Cone
open IsLocalRing
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

theorem changeGr_preserves {I J : Ideal R} (h : I = J) :
    Preserves (changeGr K (congrArg adic h)).toAlgHom := by
  subst J
  exact fun _ _ hz => hz

variable {A : Type} [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive) (x : Null G)

theorem vertexLocalization_preserves : Preserves (vertexLocalization red x).toAlgHom :=
  (coneAt_graded _).comp (changeGr_preserves (group_ideal_eq red x).symm)

theorem lieLocalization_preserves : Preserves (lieLocalization red x).toAlgHom :=
  (coneAt_graded _).comp (changeGr_preserves (lie_ideal_eq red x).symm)

theorem vertexReduction_apply (b : tangent red x) :
    vertexReduction red x (vertexLocalization red x b) =
      lieLocalization red x ((lieTangentEquiv red x).symm (tangentMap red x b)) := by
  change lieLocalization red x ((lieTangentEquiv red x).symm
    (tangentMap red x ((vertexLocalization red x).symm (vertexLocalization red x b)))) = _
  rw [AlgEquiv.symm_apply_apply]

theorem vertexReduction_term {q : ℕ} {b : tangent red x}
    (hb : b ∈ piece K (groupVertex red x) q) :
    ∃ h : tangentMap red x b ∈ adic (lieVertex red x) q,
      vertexReduction red x (vertexLocalization red x b) =
        lieLocalization red x (term (adic (lieVertex red x)) q (tangentMap red x b) h) := by
  have h := (vertex_power (tangentMap_surj red x) q _).mpr
    ⟨b, Above.of_piece hb le_rfl, rfl⟩
  refine ⟨h, ?_⟩
  rw [vertexReduction_apply]
  apply congrArg (lieLocalization red x)
  apply (lieTangentEquiv red x).injective
  rw [AlgEquiv.apply_symm_apply]
  let := coord_domain red x
  let := (tangentMap red x).toRingHom.domain_nontrivial
  let : CharP (tangent red x) 2 := (Algebra.charP_iff K _ 2).mp inferInstance
  have hg : Graded (RingHom.ker (tangentMap red x)) := Graded.of_squares (tangentMap_zero red x)
  change _ = vertexTangent (tangentMap_surj red x) hg
    (term (adic (lieVertex red x)) q (tangentMap red x b) h)
  unfold vertexTangent
  rw [AlgEquiv.trans_apply, changeGr_term, NatGrading.grEquiv_term]
  exact ((vertex_projection (tangentMap_surj red x) hg q b).trans
    (congrArg (tangentMap red x) (project_eq hb))).symm

theorem vertexReduction_comparison : Comparison (vertexReduction red x) := by
  let := coord_domain red x
  refine ⟨?_, (lieLocalization red x).surjective.comp
      ((lieTangentEquiv red x).symm.surjective.comp
        ((tangentMap_surj red x).comp (vertexLocalization red x).symm.surjective)),
    isReduced_of_injective ((lieLocalization red x).symm.trans (lieTangentEquiv red x))
      ((lieLocalization red x).symm.trans (lieTangentEquiv red x)).injective, ?_⟩
  · intro q t ht
    obtain ⟨b, rfl⟩ := (vertexLocalization red x).surjective t
    have hb := (vertexLocalization_preserves red x).symm ht
    rw [AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] at hb
    obtain ⟨h, e⟩ := vertexReduction_term red x hb
    have hz : lieLocalization red x (term (adic (lieVertex red x)) q (tangentMap red x b) h) ∈
        piece K (maximalIdeal (Stalk (lieOrigin red x))) q :=
      lieLocalization_preserves red x (mem_piece.mpr ⟨_, h, rfl⟩)
    exact Eq.mpr (congrArg (fun y => y ∈ piece K (maximalIdeal (Stalk (lieOrigin red x))) q)
      e) hz
  · intro t ht
    obtain ⟨b, rfl⟩ := (vertexLocalization red x).surjective t
    have h1 := (vertexReduction_apply red x b).symm.trans ht
    have h2 := (map_eq_zero_iff _ (lieLocalization red x).injective).mp h1
    have h3 := (map_eq_zero_iff _ (lieTangentEquiv red x).symm.injective).mp h2
    exact (map_pow (vertexLocalization red x) b 2).symm.trans
      ((congrArg _ ((tangentMap_zero red x b).mp h3)).trans (map_zero (vertexLocalization red x)))

theorem vertexReduction_polynomial (p : G.Q) :
    vertexReduction red x (vertexPolynomial red x p) =
      lieLocalization red x ((lieTangentEquiv red x).symm (lieRestrict x p)) := by
  change vertexReduction red x (vertexLocalization red x (initialMap G (groupIdeal red x) p)) = _
  rw [vertexReduction_apply, embedded]
  rfl

omit [CharP K 2] [IsAlgClosed K] in
private theorem localized_class (y : R →ₐ[K] K) {J : Ideal R} (hj : RingHom.ker y = J)
    {b : R} (hb : b ∈ adic J 1) :
    ((changeGr K (congrArg adic hj.symm)).trans (coneAt y)) (term (adic J) 1 b hb) =
      (cotangentPiece K (maximalIdeal (Stalk y)) (linearGerm y b)).val := by
  subst J
  have hzero : y b = 0 := by
    change b ∈ RingHom.ker y
    rwa [adic, pow_one] at hb
  change coneAt y (term (adic (RingHom.ker y)) 1 b hb) =
    (cotangentPiece K _ (localCotangent y ((RingHom.ker y).toCotangent (center y b)))).val
  rw [← coneAt_class, cotangentPiece_class]
  apply congrArg (coneAt y)
  exact term_congr _ (by rw [center_val, hzero, map_zero, sub_zero])

private theorem initial_linear_piece (a : A) :
    initialMap G (groupIdeal red x) (G.linearJet a) ∈ piece K (groupVertex red x) 1 := by
  have ha : G.centered a ∈ G.m ^ 1 := by rw [pow_one]; exact G.centered_mem a
  have he : G.initial red.smooth (G.centered a) ha = G.linearJet a :=
    G.adicIso_linearSymbol red.smooth a
  rw [← he, PhaseTwo.OrbitField.initial_term]
  exact mem_piece.mpr ⟨_, _, rfl⟩

private theorem linear_restriction (b : tangent red x)
    (hb : b ∈ piece K (groupVertex red x) 1) :
    vertexReduction red x (vertexLocalization red x b) =
      (cotangentPiece K (maximalIdeal (Stalk (lieOrigin red x)))
        (linearGerm (lieOrigin red x) (tangentMap red x b))).val := by
  have ht := vertexReduction_term red x hb
  have hs := localized_class (lieOrigin red x) (lie_ideal_eq red x)
    (b := tangentMap red x b) ht.choose
  exact ht.choose_spec.trans hs

theorem vertexReduction_linear (a : A) :
    vertexReduction red x (cotangentPiece K (maximalIdeal (Stalk (groupOne red x)))
      (linearGerm (groupOne red x) (groupRestrict red x a))).val =
    (cotangentPiece K (maximalIdeal (Stalk (lieOrigin red x)))
      (linearGerm (lieOrigin red x) (lieRestrict x (G.linearJet a)))).val := by
  have h := linear_restriction red x _ (initial_linear_piece red x a)
  have hm : tangentMap red x (initialMap G (groupIdeal red x) (G.linearJet a)) =
      lieRestrict x (G.linearJet a) := embedded red x (G.linearJet a)
  have hc := congrArg (fun z => (cotangentPiece K (maximalIdeal (Stalk (lieOrigin red x)))
    (linearGerm (lieOrigin red x) z)).val) hm
  exact (congrArg (vertexReduction red x) (vertexPolynomial_linear red x a).symm).trans
    (h.trans hc)

end
end SchemeMarked

#print axioms SchemeMarked.vertexReduction_term
#print axioms SchemeMarked.vertexReduction_comparison
#print axioms SchemeMarked.vertexReduction_polynomial
#print axioms SchemeMarked.vertexReduction_linear
