import PhaseTwo.UpperFieldSpace
import PhaseTwo.UpperFieldPull

/-! # Geometric support of the highest-vector form -/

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

open HeightField

theorem model_support (P : Submodule K R) (w : d.Λ → Prop)
    (h : ∀ y : p.ordinary.upperFixed F, y.val.val ∈ extendSpace p.scalar P ↔
      ∀ i, (a.equiv y).coeff i ≠ 0 → w i) (z : AddMonoidAlgebra L d.Λ) :
    z ∈ extendSpace (form_extends p u a) (P.comap (v.invariants X).val.toLinearMap) ↔
      ∀ i, z.coeff i ≠ 0 → w i := by
  obtain ⟨x,rfl⟩ := (model p u a).surjective z
  rw [model_space]
  simp only [model_coeff,Ne,sq_eq_zero_iff]
  exact h (untwist (upper_geometric p u) x)

variable {J : Increasing K R} {D Z : ℕ → Submodule K R}

def presentation
    (hh : ∀ (m : ℤ) (x : p.ordinary.upperFixed F), x.val.val ∈ extendSpace p.scalar (J.space m) ↔
      ∀ i, (a.equiv x).coeff i ≠ 0 → d.height i.val ≤ m)
    (hd : ∀ (q : ℕ) (x : p.ordinary.upperFixed F), x.val.val ∈ extendSpace p.scalar (D q) ↔
      ∀ i, (a.equiv x).coeff i ≠ 0 → d.degree i.val = q)
    (ht : ∀ (q : ℕ) (x : p.ordinary.upperFixed F), x.val.val ∈ extendSpace p.scalar (Z q) ↔
      ∀ i, (a.equiv x).coeff i ≠ 0 → q ≤ d.degree i.val) :
    Presentation v d X J D Z where
  coords := form p u a
  scalar := form_extends p u a
  height m := model_support p u a _ (fun i => d.height i.val ≤ m) (hh m)
  degree q := model_support p u a _ (fun i => d.degree i.val = q) (hd q)
  tail q := model_support p u a _ (fun i => q ≤ d.degree i.val) (ht q)
  weight {_} hs := weight_form p u a hs
  lines {_} hs := ground_monomial p u a hs

end PhaseTwo.UpperField
