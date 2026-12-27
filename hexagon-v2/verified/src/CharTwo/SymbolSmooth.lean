import CharTwo.SymbolCoordinates
import CharTwo.SymbolJetLeading

/-!
# The symmetric algebra at a smooth identity

Apply the finite-jet construction to the universal Lie-algebra-valued
tangent vector. The resulting left inverse to the polynomial presentation
proves that the identity-ideal associated graded is the polynomial ring,
compatibly with the full grading.
-/

namespace CharTwo.AffineGroup
open Symbol MvPolynomial
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] (G : AffineGroup K A)

def universalDirection : Direction G G.Q := ⟨G.linearJet, G.linearJet_product⟩

theorem eval_linearSymbol (smooth : G.Smooth) (a : A) :
    G.universalDirection.evaluate smooth (G.linearSymbol a) = G.linearJet a := by
  rw [G.linearSymbol_apply, Direction.evaluate_linear]
  exact G.linearJet_centered a

theorem eval_fromPolynomial (smooth : G.Smooth) :
    (G.universalDirection.evaluate smooth).comp G.fromPolynomial = AlgHom.id K G.Q := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, fromPolynomial_X, eval_linearSymbol, linearJet_coordLift]
  rfl

theorem fromPolynomial_bijective (smooth : G.Smooth) : Function.Bijective G.fromPolynomial := by
  have hi : Function.LeftInverse (G.universalDirection.evaluate smooth) G.fromPolynomial :=
    fun p => DFunLike.congr_fun (G.eval_fromPolynomial smooth) p
  exact ⟨hi.injective, G.fromPolynomial_surjective⟩

/-- Canonical identification with the polynomial model of the tangent space. -/
def adicIso (smooth : G.Smooth) : G.Adic ≃ₐ[K] G.Q :=
  (AlgEquiv.ofBijective G.fromPolynomial (G.fromPolynomial_bijective smooth)).symm

theorem adicIso_symm (smooth : G.Smooth) (p : G.Q) :
    (G.adicIso smooth).symm p = G.fromPolynomial p := rfl

@[simp] theorem adicIso_fromPolynomial (smooth : G.Smooth) (p : G.Q) :
    G.adicIso smooth (G.fromPolynomial p) = p :=
  (G.adicIso smooth).apply_symm_apply p

@[simp] theorem fromPolynomial_adicIso (smooth : G.Smooth) (a : G.Adic) :
    G.fromPolynomial (G.adicIso smooth a) = a :=
  (G.adicIso smooth).symm_apply_apply a

theorem adicIso_linearSymbol (smooth : G.Smooth) (a : A) :
    G.adicIso smooth (G.linearSymbol a) = G.linearJet a := by
  rw [← G.fromPolynomial_linear, adicIso_fromPolynomial]

theorem coordLift_term (i : G.Index) :
    G.fromPolynomial (X i) =
      term (adic G.m) 1 (G.coordLift i) (by rw [adic, pow_one]; exact G.coordLift_mem i) := by
  rw [fromPolynomial_X]
  exact G.linearSymbol_mem _

theorem fromPolynomial_monomial (d : G.Index →₀ ℕ) (r : K) :
    ∃ a ha, G.fromPolynomial (monomial d r) = term (adic G.m) d.degree a ha := by
  induction d using Finsupp.induction₂ with
  | zero =>
    rw [monomial_zero', C_eq_algebraMap, AlgHom.commutes, gr_algebraMap, map_zero]
    exact ⟨_, _, rfl⟩
  | add_single i n d _ _ ih =>
    clear * - G r i n d ih
    induction n with
    | zero => simpa only [Finsupp.single_zero, add_zero] using ih
    | succ n hn =>
      obtain ⟨a, ha, he⟩ := hn
      have hm : monomial (d + Finsupp.single i (n+1)) r =
          monomial (d + Finsupp.single i n) r * X i := by
        rw [X, monomial_mul_monomial, mul_one, Finsupp.single_add, ← add_assoc]
      rw [hm, map_mul, he, coordLift_term, term_mul,
        Finsupp.single_add, ← add_assoc, map_add, Finsupp.degree_single]
      exact ⟨_, _, rfl⟩

theorem fromPolynomial_component (n : ℕ) (p : G.Q) :
    proj (adic G.m) n (G.fromPolynomial p) = G.fromPolynomial (homogeneousComponent n p) := by
  induction p using MvPolynomial.induction_on' with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | monomial d r =>
    obtain ⟨a, ha, he⟩ := G.fromPolynomial_monomial d r
    have hm : monomial d r ∈ homogeneousSubmodule G.Index K d.degree :=
      (mem_homogeneousSubmodule _ _).mpr (isHomogeneous_monomial r rfl)
    rw [homogeneousComponent_of_mem hm, he, proj_term]
    split
    · exact he.symm
    · exact (map_zero _).symm

theorem fromPolynomial_grade {q : ℕ} {p : G.Q}
    (hp : p ∈ homogeneousSubmodule G.Index K q) :
    G.fromPolynomial p ∈ grade K (adic G.m) q := by
  exact (show G.fromPolynomial p ∈ homogeneous (adic G.m) q from
    ⟨G.fromPolynomial p, by rw [fromPolynomial_component, homogeneousComponent_of_mem hp,
      ite_eq_left rfl]⟩)

theorem adicIso_graded (smooth : G.Smooth) {q : ℕ} {a : G.Adic} :
    G.adicIso smooth a ∈ homogeneousSubmodule G.Index K q ↔ a ∈ grade K (adic G.m) q := by
  constructor
  · intro h
    simpa only [fromPolynomial_adicIso] using G.fromPolynomial_grade h
  · intro ha
    obtain ⟨x, hx, rfl⟩ := (mem_grade K _).mp ha
    have he := G.fromPolynomial_component q (G.adicIso smooth (term (adic G.m) q x hx))
    rw [fromPolynomial_adicIso, proj_term, ite_eq_left rfl] at he
    have h' := congrArg (G.adicIso smooth) he
    rw [adicIso_fromPolynomial] at h'
    rw [h']
    exact homogeneousComponent_mem q _

/-- The actual initial form of a function of order at least `q`. -/
def initial (smooth : G.Smooth) {q : ℕ} (a : A) (ha : a ∈ G.m ^ q) : G.Q :=
  G.adicIso smooth (term (adic G.m) q a ha)

theorem initial_homogeneous (smooth : G.Smooth) {q : ℕ} {a : A} (ha : a ∈ G.m ^ q) :
    (G.initial smooth a ha).IsHomogeneous q :=
  (mem_homogeneousSubmodule _ _).mp ((G.adicIso_graded smooth).mpr
    ((mem_grade K _).mpr ⟨_, ha, rfl⟩))

theorem initial_zero_iff (smooth : G.Smooth) {q : ℕ} {a : A} (ha : a ∈ G.m ^ q) :
    G.initial smooth a ha = 0 ↔ a ∈ G.m ^ (q+1) := by
  exact (map_eq_zero_iff (G.adicIso smooth) (G.adicIso smooth).injective).trans
    (term_eq_zero_iff (adic G.m) ha)

theorem initial_mul (smooth : G.Smooth) {p q : ℕ} {a b : A}
    (ha : a ∈ G.m ^ p) (hb : b ∈ G.m ^ q) :
    G.initial smooth (a*b) (mul_pow_mem ha hb) = G.initial smooth a ha * G.initial smooth b hb := by
  exact (congrArg (G.adicIso smooth) (term_mul (adic G.m) ha hb).symm).trans
    (map_mul (G.adicIso smooth) _ _)

end
end CharTwo.AffineGroup
