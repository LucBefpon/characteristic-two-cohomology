import SchemeMarkedAffine
import SchemeMarkedProducts

/-!
# Total degree and the cone map of a product chart

The same arrow used for the completed power series expansion induces a
graded polynomial expansion of the ordinary local tangent ring. The
grading criterion tests each coefficient, including vanishing above the
total degree. No smoothness of the residual ring is required.
-/
namespace SchemeMarked
noncomputable section

open CharTwo.Symbol PhaseTwo.Multiplicity PhaseTwo.Manuscript.Local
open PhaseTwo.Cone PhaseTwo.Orbit PhaseTwo.EtaleNeighborhood
open MvPolynomial IsLocalRing
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K R S : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] (x : R →ₐ[K] K) (n : ℕ)
local notation "m" => RingHom.ker x
local notation "M" => RingHom.ker (origin x n)
local notation "J" => maximalIdeal (Stalk x)
local notation "L" => maximalIdeal (Stalk (origin x n))

theorem extendSymbols_degree (q : ℕ) (p : MvPolynomial (Fin n) (Tangent m)) :
    extendSymbols x n p ∈ piece K M q ↔
      ∀ d : Fin n →₀ ℕ, (d.degree ≤ q ∧ p.coeff d ∈ piece K m (q-d.degree)) ∨
        p.coeff d = 0 := by
  constructor
  · intro h d
    obtain ⟨a, ha, he⟩ := mem_piece.mp h
    rw [← extractPiece_apply x n d p, ← he, extractPiece_term]
    split
    · exact Or.inl ⟨by assumption, mem_piece.mpr ⟨_, _, rfl⟩⟩
    · exact Or.inr rfl
  · intro h
    rw [p.as_sum, map_sum]
    apply Submodule.sum_mem
    intro d _
    rcases h d with ⟨hd, hm⟩ | hz
    · obtain ⟨a, ha, he⟩ := mem_piece.mp hm
      rw [← he]
      obtain ⟨hb,eb⟩ := extendSymbols_monomial x n d ha
      have ht : extendSymbols x n (monomial d (term (adic m) (q-d.degree) a ha)) ∈
          piece K M (q-d.degree+d.degree) := mem_piece.mpr ⟨_, hb, eb.symm⟩
      rwa [Nat.sub_add_cancel hd] at ht
    · rw [hz, monomial_zero, map_zero]
      exact Submodule.zero_mem _

theorem coneAt_degree (q : ℕ) (z : Tangent m) :
    coneAt x z ∈ piece K J q ↔ z ∈ piece K m q := by
  refine ⟨fun h => ?_, fun h => coneAt_graded x h⟩
  have ht := (coneAt_graded x).symm h
  rwa [AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] at ht

theorem affineCone_degree (q : ℕ) (p : MvPolynomial (Fin n) (Tangent J)) :
    affineCone x n p ∈ piece K L q ↔
      ∀ d : Fin n →₀ ℕ, (d.degree ≤ q ∧ p.coeff d ∈ piece K J (q-d.degree)) ∨
        p.coeff d = 0 := by
  obtain ⟨p, rfl⟩ := (MvPolynomial.mapAlgEquiv (Fin n) (coneAt x)).surjective p
  rw [affineCone_apply, coneAt_degree, extendSymbols_degree]
  refine forall_congr' fun d => ?_
  have h : (MvPolynomial.mapAlgEquiv (Fin n) (coneAt x) p).coeff d = coneAt x (p.coeff d) :=
    MvPolynomial.coeff_map _ _ _
  rw [h, coneAt_degree, map_eq_zero_iff _ (coneAt x).injective]

variable {x n} {y z : S →ₐ[K] K}

private theorem pull_ker (F : Arrow (Germ.eval x) (Germ.eval y)) :
    maximalIdeal (Stalk x) = RingHom.ker ((Germ.eval y).comp F.f) := by
  rw [F.point, eval_ker]

def chartCone (F : Arrow (Germ.eval x) (Germ.eval y)) :
    Tangent (maximalIdeal (Stalk x)) ≃ₐ[K] Tangent (maximalIdeal (Stalk y)) :=
  (changeGr K (congrArg adic (pull_ker F))).trans
    (F.jet.gradedEquiv.trans (changeGr K (congrArg adic (eval_ker y))))

theorem chartCone_term (F : Arrow (Germ.eval x) (Germ.eval y)) {q : ℕ}
    {b : Stalk x} (hb : b ∈ maximalIdeal (Stalk x) ^ q) :
    ∃ h : F.f b ∈ maximalIdeal (Stalk y) ^ q,
      chartCone F (term (adic (maximalIdeal (Stalk x))) q b hb) =
        term (adic (maximalIdeal (Stalk y))) q (F.f b) h := by
  have h : b ∈ adic (RingHom.ker ((Germ.eval y).comp F.f)) q := by
    rw [← pull_ker F]
    exact hb
  have ht : F.jet.gradedEquiv (term _ q b h) =
      term (adic (RingHom.ker (Germ.eval y))) q (F.f b) (preserves_power rfl q h) :=
    gradedArrow_term (f := F.f) (y := Germ.eval y) rfl h
  rw [chartCone, AlgEquiv.trans_apply, AlgEquiv.trans_apply, changeGr_term, ht, changeGr_term]
  exact ⟨_, rfl⟩

theorem chartCone_graded (F : Arrow (Germ.eval x) (Germ.eval y)) :
    Preserves (chartCone F).toAlgHom := by
  intro q t ht
  obtain ⟨b, hb, rfl⟩ := mem_piece.mp ht
  obtain ⟨h, he⟩ := chartCone_term F hb
  exact mem_piece.mpr ⟨_, h, he.symm⟩

def productCone (F : Arrow (Germ.eval x) (Germ.eval (origin z n))) :
    Tangent (maximalIdeal (Stalk x)) ≃ₐ[K]
      MvPolynomial (Fin n) (Tangent (maximalIdeal (Stalk z))) :=
  (chartCone F).trans (affineCone z n).symm

theorem productCone_term (F : Arrow (Germ.eval x) (Germ.eval (origin z n))) {q : ℕ}
    {b : Stalk x} (hb : b ∈ maximalIdeal (Stalk x) ^ q) :
    ∃ h : F.f b ∈ maximalIdeal (Stalk (origin z n)) ^ q,
      affineCone z n (productCone F (term (adic (maximalIdeal (Stalk x))) q b hb)) =
        term (adic (maximalIdeal (Stalk (origin z n)))) q (F.f b) h := by
  rw [productCone, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
  exact chartCone_term F hb

theorem productCone_degree (F : Arrow (Germ.eval x) (Germ.eval (origin z n)))
    (q : ℕ) (a : Tangent (maximalIdeal (Stalk x))) :
    a ∈ piece K (maximalIdeal (Stalk x)) q ↔
      ∀ d : Fin n →₀ ℕ,
        (d.degree ≤ q ∧ (productCone F a).coeff d ∈
          piece K (maximalIdeal (Stalk z)) (q-d.degree)) ∨ (productCone F a).coeff d = 0 := by
  rw [← affineCone_degree, productCone, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
  refine ⟨fun h => chartCone_graded F h, fun h => ?_⟩
  have ht := (chartCone_graded F).symm h
  rwa [AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] at ht

end
end SchemeMarked

#print axioms SchemeMarked.extendSymbols_degree
#print axioms SchemeMarked.affineCone_degree
#print axioms SchemeMarked.chartCone_term
#print axioms SchemeMarked.chartCone_graded
#print axioms SchemeMarked.productCone
#print axioms SchemeMarked.productCone_term
#print axioms SchemeMarked.productCone_degree
