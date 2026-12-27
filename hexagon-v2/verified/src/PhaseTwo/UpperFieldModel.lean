import PhaseTwo.UpperFieldGeometric
import PhaseTwo.UpperFieldMonoid

/-! # Highest vectors over the ground field and their geometric weight support -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {H : AffineGroup K B}
variable {L S : Type} [Field L] [Algebra K L] [CharP K 2] [CharP L 2]
    [Algebra.FiniteType K A] [CommRing S] [Algebra L S]
    {F : (G.extendField L).Flag} {v : H.Hom G.frobeniusTwist}
    {e : R →+* S} {X : G.frobeniusTwist.AlgebraAction R}
    {Y : (G.extendField L).AlgebraAction S}

open Lattice AddMonoidAlgebra
variable [IsAlgClosed L] {d : F.Data} (p : Geometric X Y e) (u : Upper v F)
    (a : d.UpperIso p.ordinary)

/-- The geometric algebra, with scalars corrected from the untwisted action. -/
def model : (v.scalarExtension L).invariants p.action ≃ₐ[L] AddMonoidAlgebra L d.Λ :=
  retwist (upper_geometric p u) a.equiv

theorem model_coeff (x : (v.scalarExtension L).invariants p.action) (i : d.Λ) :
    (model p u a x).coeff i =
      (a.equiv (untwist (upper_geometric p u) x)).coeff i ^ 2 :=
  retwist_coeff _ _ _ _

theorem model_weight (x : (v.scalarExtension L).invariants p.action) (b : F.P) :
    (∀ t, p.action.act ((G.relativeFrobenius.scalarExtension L).point (F.T.τ t)) x.val =
      (character b t : L)^2 • x.val) ↔
    ∀ i : d.Λ, i.val ≠ b → (model p u a x).coeff i = 0 := by
  simp only [model_coeff,sq_eq_zero_iff]
  rw [← a.weight,d.eig_iff]
  apply forall_congr'
  intro t
  rw [p.points,AlgebraAction.act_rep]
  exact (Y.untwist_weight p.smooth p.factors _ _ _).symm

/-- Ground elements as geometric monoid polynomials. -/
def form : v.invariants X →+* AddMonoidAlgebra L d.Λ :=
  (model p u a).toAlgHom.toRingHom.comp (restrict p.scalar p.coaction v)

theorem form_extends : Scalar.Extends K L (form p u a) :=
  (extends_restrict p.scalar p.coaction v).transport AlgEquiv.refl (model p u a) (fun _ => rfl)

def tensor : L ⊗[K] v.invariants X ≃ₐ[L] AddMonoidAlgebra L d.Λ :=
  (form_extends p u a).equiv

theorem tensor_tmul (c : L) (x : v.invariants X) :
    tensor p u a (c ⊗ₜ[K] x) = c • form p u a x :=
  (form_extends p u a).equiv_tmul c x

def vector (x : v.invariants X) : p.ordinary.upperFixed F :=
  untwist (upper_geometric p u) (restrict p.scalar p.coaction v x)

theorem vector_val (x : v.invariants X) : (vector p u x).val = Untwist.of L S (e x.val) :=
  rfl

theorem form_coeff (x : v.invariants X) (i : d.Λ) :
    (form p u a x).coeff i = (a.equiv (vector p u x)).coeff i ^ 2 :=
  model_coeff p u a _ i

theorem form_weight (x : v.invariants X) (b : F.P) :
    (∀ t, Y.act (F.T.τ t) (e x.val) = (character b t : L)^2 • e x.val) ↔
    ∀ i : d.Λ, i.val ≠ b → (form p u a x).coeff i = 0 := by
  have h := model_weight p u a (restrict p.scalar p.coaction v x) b
  simp only [p.points,restrict_val] at h
  exact h

end PhaseTwo.UpperField
