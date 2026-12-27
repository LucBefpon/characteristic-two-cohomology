import PhaseTwo.ManuscriptLateSpinDivisibility

/-! # Corollary 12.4, singularities of the full central preimage

No radical or normalization is taken in forming the preimage. The
quadratic cover over the reduced orthogonal rank locus is itself a
normal Gorenstein domain.
-/
namespace PhaseTwo.ManuscriptLate.Spin
open SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}
open scoped Matrix
open Pf (Rect select Polys evaluation pointV)
open CharTwo.AffineGroup.Representation
attribute [local instance] Sp.finite
variable [CharP K 2] [IsAlgClosed K]
attribute [local instance] coord_dom coord_char
open CharTwo

local instance locus_domain : IsDomain (Locus K n r alt) :=
  Function.Injective.isDomain _ (twisted_injective K n r alt)

local instance locus_char : CharP (Locus K n r alt) 2 :=
  charP_of_injective_algebraMap (algebraMap K _).injective 2

theorem criterion (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    (hr : 1 ≤ r) (hn : r ≤ n) (heven : alt = true → Even r) :
    Criterion (parameter K n r alt) := by
  intro a b h z he
  let := (singularities K n r alt).1
  apply (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
  apply contract
  have hd := divisibility (generic K n) hr hn heven he
  have hi : Sp.evaluate K (generic K n) = AlgHom.id K (Sp.Coord K n) :=
    Sp.hom_ext fun i j => Sp.eval_entry K _ i j
  rw [hi,AlgHom.id_apply,AlgHom.id_apply] at hd
  rw [map_pow,map_pow]
  exact hd

abbrev Cover (K : Type) [Field K] (n r : ℕ) (alt : Bool) := Double (parameter K n r alt)

theorem preimage (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    (hr : 1 ≤ r) (hn : r ≤ n) (heven : alt = true → Even r) :
    IsDomain (Cover K n r alt) ∧ IsIntegrallyClosed (Cover K n r alt) ∧
      Gorenstein (Cover K n r alt) := by
  obtain ⟨hi,hg,_⟩ := singularities K n r alt
  have h := criterion K hr hn heven
  exact ⟨domain h,normal h,gorenstein _ hg⟩

end
end PhaseTwo.ManuscriptLate.Spin
