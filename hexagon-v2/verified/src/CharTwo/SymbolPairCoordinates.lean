import CharTwo.SymbolPairComparison

/-!
# Changing coordinates of the represented functor

The pullback on characters is transitive for three presentations and
three arbitrary pairs. When the images of the two chosen subgroups in
the functor agree, the unadjusted change of coordinates realizes the
comparison over every test algebra.
-/
namespace CharTwo.GroupFunctor.Coordinates
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.Isomorphism CharTwo.Lattice

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {F : GroupFunctor K}
    (P : F.Coordinates A) (Q : F.Coordinates B) (L : F.Coordinates C)

include P Q in
theorem finiteType_change [Algebra.FiniteType K A] : Algebra.FiniteType K B :=
  Algebra.FiniteType.of_surjective (P.change Q).coordinates.symm.toAlgHom
    (P.change Q).coordinates.symm.surjective

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (red : F.Reductive)
    {r l m : ℕ} (p : P.groupScheme.SchemePairs r) (q : Q.groupScheme.SchemePairs l)

/-- The second coordinate algebra is arbitrary. Its finite type follows
from representability of the very same functor by the first algebra. -/
theorem compare_scheme_pairs :
    letI := P.finiteType_change Q
    let s := P.reductive_iff.mp red
    let t := Q.reductive_iff.mp red
    let E := p.flag s
    let J := q.flag t
    let c := (P.change Q).matching t E J
    p.Transport s q t ((P.change Q).adjusted t E J) ∧ Nonempty E.Data ∧ Nonempty J.Data ∧
      ∀ (b : E.Data) (d : J.Data),
        b.WeightsAndDegrees s ∧ d.WeightsAndDegrees t ∧ c.Comparison b d s t := by
  let := P.finiteType_change Q
  exact (P.change Q).compare_pairs (P.reductive_iff.mp red) (Q.reductive_iff.mp red) p q

variable [Algebra.FiniteType K B]

theorem compare_fixed_inputs
    (ht : ∀ x, x ∈ (p.val.1.hom K).range ↔
      (Q.points K).symm (P.points K x) ∈ (q.val.1.hom K).range)
    (hb : ∀ x, x ∈ p.val.2.points K ↔ (Q.points K).symm (P.points K x) ∈ q.val.2.points K) :
    let s := P.reductive_iff.mp red
    let t := Q.reductive_iff.mp red
    p.Transport s q t (P.change Q) ∧
      ∃ c : (P.change Q).Alignment (p.flag s) (q.flag t),
        (P.change Q).pullWeights t (p.flag s) (q.flag t) = c.e ∧
        ∀ (b : (p.flag s).Data) (d : (q.flag t).Data), c.Comparison b d s t := by
  have he (x : P.groupScheme.Point K) :
      (Q.points K).symm (P.points K x) = (P.change Q).hom.point x :=
    (Q.points K).symm_apply_eq.mpr (P.change_points Q x).symm
  apply (P.change Q).compare_preserved
  exact ⟨fun x => by rw [← he x];exact ht x,fun x => by rw [← he x];exact hb x⟩

def weightChange : Lattice l ≃ₗ[ℤ] Lattice r :=
  (P.change Q).pullWeights (Q.reductive_iff.mp red)
    (p.flag (P.reductive_iff.mp red)) (q.flag (Q.reductive_iff.mp red))

theorem weightChange_self : P.weightChange P red p p = LinearEquiv.refl ℤ (Lattice r) := by
  have he (x : P.groupScheme.Point K) : (P.change P).hom.point x = x :=
    (P.points K).injective (P.change_points P x)
  let J := p.flag (P.reductive_iff.mp red)
  apply (P.change P).pullWeights_unique _ J J _ (g := 1)
  · intro x
    rw [he,inv_one,one_mul,mul_one]
  intro v
  rw [he,inv_one,one_mul,mul_one]
  exact congrArg J.T.τ (funext fun k => (character_unit v k).symm)

theorem weightChange_trans [Algebra.FiniteType K C] (w : L.groupScheme.SchemePairs m) :
    P.weightChange L red p w =
      (Q.weightChange L red q w).trans (P.weightChange Q red p q) := by
  apply (P.change Q).pullWeights_comp _ _ (q.flag (Q.reductive_iff.mp red)) (Q.change L)
  intro x
  apply (L.points K).injective
  rw [P.change_points,Q.change_points,P.change_points]

theorem weightChange_inverse : (P.weightChange Q red p q).symm = Q.weightChange P red q p := by
  apply LinearEquiv.ext
  intro a
  apply (P.weightChange Q red p q).injective
  rw [LinearEquiv.apply_symm_apply]
  exact DFunLike.congr_fun ((P.weightChange_self red p).symm.trans
    (P.weightChange_trans Q P red p q p)) a

end
end CharTwo.GroupFunctor.Coordinates
