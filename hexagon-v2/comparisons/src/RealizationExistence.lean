import RealizationSmooth
import RealizationNormal
import RealizationWeights
import RealizationSimple
import PhaseTwo.ManuscriptEarlyFormsCorollary

/-! # The representation and parity form on a matched characteristic-zero group -/

noncomputable section
namespace PhaseTwo.Manuscript.Forms

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.FaceData CharTwo.Symbol
open Realization
set_option autoImplicit false

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}
  {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data}

/-- The match acts on the whole lattice, so transfers dominance even
for a group with a central torus or an intermediate isogeny type. -/
theorem Match.dominant_iff (e : Match d E) (a : F.P) :
    E.Dominant (e.wt a) ↔ d.Dominant a := by
  constructor
  · intro h b hb
    rw [← e.coroot b hb a]
    exact h _ ((e.positive b).mpr hb)
  intro h b hb
  obtain ⟨c,rfl⟩ := e.wt.surjective b
  have hc := (e.positive c).mp hb
  rw [e.coroot c hc]
  exact h _ hc

variable [CharZero L] [IsAlgClosed L] [Algebra.FiniteType L B] [IsDomain B]

/-- Existence on a fixed target for every dominant character, without
a simply connectedness, normality or highest-weight-module hypothesis. -/
theorem Geometry.irreducible (g : Geometry E) {a : D.P} (ha : E.Dominant a) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module L M) (_ : Module.Finite L M)
      (V : H.Representation M) (v : M), Highest E V a v ∧ SimpleAction V.onPoints := by
  let := groupNormal H
  exact irreducibleOfFunction g (dominantFunction g ha)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

omit [CharZero L] in
theorem Match.geometry (e : Match d E) (red : G.Reductive) (sm : H.Smooth)
    (cartan : Cartan E) : Geometry E := by
  obtain ⟨_,hr,_,_⟩ := reductive_root_hypotheses d red
  exact ⟨cartan,sm,H.separating_of_reduced,e.reduced hr⟩

/-- Corollary 11.1 including the existence of the irreducible on any
matched realization. The group, flag and match remain inputs. -/
theorem exists_corollary11_1 (red : G.Reductive) (e : Match d E)
    (cartan : Cartan E) (i : d.Λ) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module L M) (_ : Module.Finite L M)
      (V : H.Representation M) (v : M) (Q : M →ₗ[L] Module.Dual L M),
      Highest E V (e.wt i.val) v ∧ SimpleAction V.onPoints ∧ Form V Q ∧
      (Even (d.degree i.val) → ∀ x y, Q x y = Q y x) ∧
      (Odd (d.degree i.val) → ∀ x, Q x x = 0) := by
  have sm : H.Smooth := smoothTarget H
  obtain ⟨M,hM,mM,fM,V,v,hi,hs⟩ := (e.geometry red sm cartan).irreducible
    ((e.dominant_iff i.val).mpr i.property.2)
  obtain ⟨Q,hQ,hpar⟩ := corollary11_1 red e sm cartan i V v hi hs
  exact ⟨M,hM,mM,fM,V,v,Q,hi,hs,hQ,hpar⟩

#check @corollary11_1
#check @exists_corollary11_1
#print axioms Geometry.irreducible
#print axioms exists_corollary11_1

end PhaseTwo.Manuscript.Forms
