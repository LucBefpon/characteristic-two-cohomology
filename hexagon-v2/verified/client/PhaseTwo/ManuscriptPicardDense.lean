import PhaseTwo.ManuscriptPicardMotions

/-!
# From the dense geometric conjugacy class to descent of the cocycle

Only the topological density of the class is used here. Functions are
tested after extension of scalars, including when the base is imperfect.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L A B C R T : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

/-- A conjugacy class dense in the full geometric unipotent locus. -/
def DenseClass (p : ℕ) (H : AffineGroup K B) (L : Type) [Field L] [Algebra K L] : Prop :=
  ∃ u : H.Point L, Power p u ∧ ∀ Z : Set (H.Point L), H.Closed Z →
    (∀ g : H.Point L, g*u*g⁻¹ ∈ Z) → ∀ x : H.Point L, Power p x → x ∈ Z

theorem level (b : B) (c : L) : H.Closed {x : H.Point L | x.eval b = c} := by
  intro x hx
  refine ⟨fun y => y.eval b-c,?_,sub_ne_zero.mpr hx,fun y hy => sub_eq_zero.mpr hy⟩
  refine ⟨2,![b,1],![1,-c],fun y => ?_⟩
  simp [Fin.sum_univ_two,sub_eq_add_neg]

variable [Fact p.Prime] [CharP K p] [Algebra.FiniteType K B] [IsDomain (L ⊗[K] Coord p H)]

namespace Path

theorem specialize_value (y : H.Point L[X]) (g : Coord p H →ₐ[K] L) (t : L) (b : B) :
    Scalar.extend L g (specialize p y t (up L (restrict p H b))) =
      (Point.extend (ev K t) y * point g * (Point.extend (ev K t) y)⁻¹).eval b := by
  let r := (Scalar.extend L g).restrictScalars K
  have hl : r.comp (includeLeft : L →ₐ[K] L ⊗[K] Coord p H) = AlgHom.id K L := by
    apply AlgHom.ext
    intro a
    exact ((Scalar.extend L g).commutes a).trans (Algebra.algebraMap_self_apply _)
  have hr : r.comp (up L) = g := AlgHom.ext (Scalar.extend_one L g)
  have h := specialize_test (p := p) y t r
  rw [hl,hr] at h
  exact congrArg (fun z => z.eval b) h

variable [Algebra.FiniteType K A] [IsDomain (L ⊗[K] Coord p G)]

theorem constant (π : H.Hom G) (s : Preserves p j) (hc : Central j)
    (hp : Paths (H.extendField L)) (hd : DenseClass p H L)
    (b : B) (hb : ∀ m : s.action.Motion (pull p π) L,
      m.q (up L (restrict p H b)) = up L (restrict p H b)) :
    ∀ x : H.Point L, Power p x → x.eval b = (1 : H.Point L).eval b := by
  obtain ⟨u,hu,hd⟩ := hd
  have he : ∀ x : H.Point L, Power p x → x.eval b = u.eval b := by
    apply hd _ (level b (u.eval b))
    intro g
    obtain ⟨y,h₀,h₁⟩ := restrict_paths hp g
    have h := congrArg (Scalar.extend L (toPoint hu.on)) (hb (motion π s hc y h₀))
    change Scalar.extend L (toPoint hu.on) (specialize p y 1 (up L (restrict p H b))) =
      Scalar.extend L (toPoint hu.on) ((1:L) ⊗ₜ[K] restrict p H b) at h
    rw [specialize_value,h₁,point_toPoint,Scalar.extend_one,toPoint_eval] at h
    exact h
  exact fun x hx => (he x hx).trans (he 1 (Power.one _)).symm

theorem dense [IsAlgClosed L] (π : H.Hom G) (s : Preserves p j) (hc : Central j)
    (hp : Paths (H.extendField L)) (hd : DenseClass p H L) :
    s.action.DenseMotions (pull p π) L := by
  intro a ha
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (ideal p H) a
  refine ⟨H.ε b,up_injective (K := K) L ?_⟩
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  apply (Vertex.vanishes_iff_radical L ⊥ _).mp
  intro g _
  rw [map_sub,sub_eq_zero]
  have he := constant π s hc hp hd b ha _ (point_power (Scalar.restrict L g))
  exact he.trans (((Scalar.restrict L g).commutes (H.ε b)).symm)

end Path
end PhaseTwo.ManuscriptPicard.Unipotent
