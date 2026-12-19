import CharTwo.AdicLinearAction
import CharTwo.OperatorProducts

/-! # Equivariance of all initial forms over arbitrary ground fields -/
namespace CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
open Symbol
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A}

theorem AlgebraAction.action_scalar (X : G.AlgebraAction B) (u : G.Dual) (c : K) :
    X.rep.action u (algebraMap K B c) = algebraMap K B (c * u.lin 1) := by
  have h : X.rep.action u 1 = algebraMap K B (u.lin 1) := by
    change Bar.FiniteGroup.slice u.lin (X.ρ 1) = _
    rw [map_one]
    exact (Bar.FiniteGroup.slice_simple u.lin (1 : B) 1).trans
      (Algebra.algebraMap_eq_smul_one _).symm
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h, Algebra.smul_def, map_mul]

variable [CharP K 2] [Algebra.FiniteType K A] (G) (s : G.Smooth)

/-- Graph of the q-th initial form. The order condition is part of the graph. -/
def IsInitial (s : G.Smooth) (q : ℕ) (a : A) (p : G.Q) : Prop :=
  ∃ ha : a ∈ G.m ^ q, G.initial s a ha = p

namespace IsInitial
variable {G s} {q n : ℕ} {a b : A} {p r : G.Q}

theorem add (h : G.IsInitial s q a p) (k : G.IsInitial s q b r) :
    G.IsInitial s q (a+b) (p+r) := by
  obtain ⟨ha, rfl⟩ := h
  obtain ⟨hb, rfl⟩ := k
  refine ⟨Ideal.add_mem _ ha hb, ?_⟩
  unfold initial
  rw [← map_add, term_add]

theorem mul (h : G.IsInitial s q a p) (k : G.IsInitial s n b r) :
    G.IsInitial s (q+n) (a*b) (p*r) := by
  obtain ⟨ha, rfl⟩ := h
  obtain ⟨hb, rfl⟩ := k
  exact ⟨_, G.initial_mul s ha hb⟩

theorem sum {ι : Type} (S : Finset ι) (x : ι → A) (y : ι → G.Q)
    (h : ∀ i ∈ S, G.IsInitial s q (x i) (y i)) :
    G.IsInitial s q (∑ i ∈ S, x i) (∑ i ∈ S, y i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ⟨Ideal.zero_mem _, (G.initial_zero_iff s _).mpr (Ideal.zero_mem _)⟩
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem equivariant_mul
    (h : ∀ u, G.IsInitial s q (G.conjugation.rep.action u a) (G.adjoint.rep.action u p))
    (k : ∀ u, G.IsInitial s n (G.conjugation.rep.action u b) (G.adjoint.rep.action u r))
    (u : G.Dual) :
    G.IsInitial s (q+n) (G.conjugation.rep.action u (a*b)) (G.adjoint.rep.action u (p*r)) := by
  obtain ⟨S, f, g, h₁, h₂⟩ := G.conjugation.action_products G.adjoint a b p r u
  rw [h₁, h₂]
  exact sum _ _ _ fun i _ => (h (f i)).mul (k (g i))

end IsInitial

theorem initial_residue (a : A) (ha : a ∈ G.m ^ 0) :
    G.initial s a ha = algebraMap K G.Q (G.ε a) := by
  unfold initial
  rw [G.residue_term, AlgEquiv.commutes]

theorem initial_jet (a : A) (ha : a ∈ G.m ^ 1) :
    G.initial s a ha = G.linearJet a := by
  unfold initial
  rw [← G.linearSymbol_mem ha, G.adicIso_linearSymbol]

theorem initial_add {q : ℕ} {a b : A} (ha : a ∈ G.m ^ q) (hb : b ∈ G.m ^ q) :
    G.initial s (a+b) (Ideal.add_mem _ ha hb) = G.initial s a ha + G.initial s b hb :=
  ((IsInitial.add (G := G) (s := s) ⟨ha, rfl⟩ ⟨hb, rfl⟩).choose_spec)

theorem initial_action {q : ℕ} {a : A} (ha : a ∈ G.m ^ q) (u : G.Dual) :
    G.IsInitial s q (G.conjugation.rep.action u a) (G.adjoint.rep.action u (G.initial s a ha)) := by
  induction q generalizing a u with
  | zero =>
    refine ⟨mem_zero (adic G.m) _, ?_⟩
    rw [initial_residue, initial_residue, conjugation_residue, AlgebraAction.action_scalar]
  | succ n ih =>
    have hm : a ∈ G.m ^ n * G.m := by rw [← pow_succ]; exact ha
    suffices ∀ (b : A) (hb : b ∈ G.m ^ n * G.m), G.IsInitial s (n+1)
        (G.conjugation.rep.action u b)
        (G.adjoint.rep.action u (G.initial s b (by rw [pow_succ]; exact hb : b ∈ G.m ^ (n+1)))) by
      exact this a hm
    intro b hb
    induction hb using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      have hy' : y ∈ G.m ^ 1 := by rwa [pow_one]
      rw [G.initial_mul s hx hy', G.initial_jet]
      apply IsInitial.equivariant_mul (ih hx)
      intro w
      refine ⟨by rw [pow_one]; exact G.conjugation_mem w hy, ?_⟩
      rw [G.initial_jet, G.jet_action]
    | add x hx y hy ix iy =>
      have hx' : x ∈ G.m ^ (n+1) := by rwa [pow_succ]
      have hy' : y ∈ G.m ^ (n+1) := by rwa [pow_succ]
      rw [G.initial_add s hx' hy', map_add, map_add]
      exact ix.add iy

include s

theorem conjugation_filtered {q : ℕ} {a : A} (ha : a ∈ G.m ^ q) (u : G.Dual) :
    G.conjugation.rep.action u a ∈ G.m ^ q := (G.initial_action s ha u).choose

theorem adjoint_graded {q : ℕ} {p : G.Q}
    (hp : p ∈ MvPolynomial.homogeneousSubmodule G.Index K q) (u : G.Dual) :
    G.adjoint.rep.action u p ∈ MvPolynomial.homogeneousSubmodule G.Index K q := by
  obtain ⟨t, rfl⟩ := (G.adicIso s).surjective p
  obtain ⟨a, ha, rfl⟩ := (mem_grade K _).mp ((G.adicIso_graded s).mp hp)
  obtain ⟨hb, h⟩ := G.initial_action s ha u
  change G.adjoint.rep.action u (G.initial s a ha) ∈ MvPolynomial.homogeneousSubmodule G.Index K q
  rw [← h]
  exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (G.initial_homogeneous s hb)

end
end CharTwo.AffineGroup
