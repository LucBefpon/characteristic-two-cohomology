import CharTwo.VertexSymmetricCotangent

/-!
# The intrinsic initial form in every order

The formula agrees with the linear quotient map on the actual subspace
of regular functions of order at least `q`. The symmetric powers are
defined by products of covectors. In particular a representative of
higher order maps to zero in the specified degree.
-/

namespace CharTwo.AffineGroup.Cochains
open Symbol Frontier.Tate
noncomputable section
set_option autoImplicit false

variable {K A R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (U : G.Cochains R) (s : G.Smooth)

/-- Identity-ideal subquotient identified with the intrinsic symmetric power. -/
def initialIso (q : ℕ) :
    layerQuotient K (adic G.m) q ≃ₗ[K] U.part q :=
  layerIso (U.fromAdic s) (U.part q) (fun _ => U.fromAdic_mem s)

/-- The form `in_q(a)` in the chosen symmetric algebra. -/
def initial {q : ℕ} (a : A) (ha : a ∈ G.m ^ q) : R :=
  U.fromAdic s (term (adic G.m) q a ha)

theorem initialIso_class {q : ℕ} {a : A} (ha : a ∈ G.m ^ q) :
    (U.initialIso s q (layerClass K (adic G.m) q a ha)).val = U.initial s a ha :=
  layerIso_class _ _ _ _ _

theorem initial_part {q : ℕ} {a : A} (ha : a ∈ G.m ^ q) :
    U.initial s a ha ∈ U.part q :=
  (U.fromAdic_mem s).mpr ((mem_grade K _).mpr ⟨a,ha,rfl⟩)

theorem initial_fromQ {q : ℕ} {a : A} (ha : a ∈ G.m ^ q) :
    U.initial s a ha = U.fromQ (G.initial s a ha) := rfl

theorem initial_change (V : G.Cochains S) {q : ℕ} {a : A} (ha : a ∈ G.m ^ q) :
    U.change V (U.initial s a ha) = V.initial s a ha :=
  G.polynomialModel.change_change U V (G.initial s a ha)

theorem initial_eq_iff {q : ℕ} {a b : A} (ha : a ∈ G.m ^ q) (hb : b ∈ G.m ^ q) :
    U.initial s a ha = U.initial s b hb ↔ a - b ∈ G.m ^ (q+1) :=
  (U.fromAdic s).injective.eq_iff.trans (term_eq_iff (adic G.m) ha hb)

theorem initial_zero_iff {q : ℕ} {a : A} (ha : a ∈ G.m ^ q) :
    U.initial s a ha = 0 ↔ a ∈ G.m ^ (q+1) :=
  (map_eq_zero_iff U.fromQ U.fromQ.injective).trans (G.initial_zero_iff s ha)

theorem initial_residue (a : A) :
    U.initial s a (mem_zero (adic G.m) a) = algebraMap K R (G.ε a) := by
  exact (congrArg (U.fromAdic s) (G.residue_term a)).trans ((U.fromAdic s).commutes _)

theorem initial_one {a : A} (ha : a ∈ G.m ^ 1) :
    U.initial s a ha = U.linear (G.jetCovector a) := by
  exact (congrArg (U.fromAdic s) (G.linearSymbol_mem ha).symm).trans (U.fromAdic_linear s a)

theorem initial_cotangent (x : layerQuotient K (adic G.m) 1) :
    (U.initialIso s 1 x).val = U.linear (G.cotangentIso x) := by
  obtain ⟨a,ha,rfl⟩ := layerClass_surjective K (adic G.m) 1 x
  rw [initialIso_class, initial_one, G.cotangentIso_apply]

theorem initial_add {q : ℕ} {a b : A} (ha : a ∈ G.m ^ q) (hb : b ∈ G.m ^ q) :
    U.initial s (a+b) ((G.m ^ q).add_mem ha hb) = U.initial s a ha + U.initial s b hb := by
  exact (congrArg (U.fromAdic s) (term_add (adic G.m) ha hb).symm).trans
    (map_add (U.fromAdic s) _ _)

theorem initial_mul {p q : ℕ} {a b : A} (ha : a ∈ G.m ^ p) (hb : b ∈ G.m ^ q) :
    U.initial s (a*b) (mul_pow_mem ha hb) = U.initial s a ha * U.initial s b hb := by
  exact (congrArg (U.fromAdic s) (term_mul (adic G.m) ha hb).symm).trans
    (map_mul (U.fromAdic s) _ _)

/-- The first increase of order under inversion and transfer is exactly
the cochain differential in any symmetric algebra. -/
theorem D_initial {q : ℕ} {a : A} (ha : a ∈ G.m ^ q) :
    U.D.d (U.initial s a ha) = U.initial s (a + G.σ a) (G.inversion_raises ha) := by
  exact (U.D_fromQ (G.initial s a ha)).trans (congrArg U.fromQ (G.inversion_d s ha))

/-- Fixed representatives determine cycles. -/
def initialCycle {q : ℕ} (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    U.D.cycles := U.chain.mapCycles (G.initialCycle s a ha)

theorem initialCycle_val {q : ℕ} (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    (U.initialCycle s a ha).val = U.initial s a.val ha := rfl

theorem initialCycle_change (V : G.Cochains S) {q : ℕ} (a : fixedRing G.σ.toRingHom)
    (ha : a.val ∈ G.m ^ q) :
    (U.changeChain V).mapCycles (U.initialCycle s a ha) = V.initialCycle s a ha :=
  Subtype.ext (U.initial_change s V ha)

theorem initialClass_change (V : G.Cochains S) {q : ℕ} (a : fixedRing G.σ.toRingHom)
    (ha : a.val ∈ G.m ^ q) :
    (U.changeChain V).cohomology (U.D.cls (U.initialCycle s a ha)) =
      V.D.cls (V.initialCycle s a ha) :=
  congrArg V.D.cls (U.initialCycle_change s V a ha)

theorem initialClass_degree {q : ℕ} (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    U.D.cls (U.initialCycle s a ha) ∈ U.degree q :=
  U.D.mem_piece.mpr ⟨U.initialCycle s a ha, U.initial_part s ha, rfl⟩

theorem initialClass_agree {q : ℕ} (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q) :
    U.fromCohomology (G.comparison (G.initialClass s a ha)) =
      U.D.cls (U.initialCycle s a ha) := by
  rw [G.initialClass_poly]
  rfl

end
end CharTwo.AffineGroup.Cochains
