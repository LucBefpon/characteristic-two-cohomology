import PhaseTwo.ManuscriptPicardFlagOrbit
import PhaseTwo.ManuscriptPicardCharacterFibre

/-!
# The split inputs tested at one regular unipotent

For one geometric element of the unipotent radical, check density
of its conjugacy class and the two elementary flag tests. The full
incidence condition on the generic fibre and the density needed for
descent then follow.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000

open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L E A B C R T : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

namespace Incidence

variable {U : AffineGroup K C} {κ : U.Hom G} {β : H.Hom G}

/-- The data and tests over the splitting field and the geometric field. -/
structure Regular (p : ℕ) (κ : U.Hom G) (β : H.Hom G) (x : U.Point L) : Prop where
  upper : Upper p κ
  subgroup : β.ClosedImmersion
  smooth : SmoothConnected H
  normalizes : Normalizes κ β
  dense : Dense p (κ.point x)
  unique : Standard κ β (κ.point x)
  tangent : Rigid κ β (κ.point x)

variable [IsAlgClosed L]

theorem Regular.borel [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A] (hs : SmoothConnected G)
    {x : U.Point L} (d : Regular p κ β x) : BorelData p κ β := by
  have h₁ := d.unique.dual d.upper d.subgroup d.smooth d.normalizes d.tangent
  have h₂ := d.dense.geometric ((d.upper.power L x).map κ) hs d.upper.closed d.subgroup h₁
  exact ⟨d.upper,d.subgroup,d.smooth,d.normalizes,h₂.unique d.upper d.subgroup d.smooth d.normalizes⟩

omit [IsAlgClosed L] in
theorem closed_over {Z : Set (G.Point L)} (h : G.Closed Z) :
    (G.extendField E).Closed (G.restrictPoint E L ⁻¹' Z) := by
  intro x hx
  obtain ⟨f,⟨n,b,c,hf⟩,hne,hz⟩ := h _ hx
  exact ⟨f ∘ G.restrictPoint E L,⟨n,fun i => up (K := K) E (b i),c,fun y => hf _⟩,
    hne,fun y hy => hz _ hy⟩

omit [IsAlgClosed L] in
theorem Dense.restrict {x : (G.extendField E).Point L} (hd : Dense p x) (hp : Power p x) :
    DenseClass p G L := by
  let e := G.restrictPoint E L
  refine ⟨e x,?_,?_⟩
  · obtain ⟨n,hn⟩ := hp
    exact ⟨n,by rw [← map_pow,hn,map_one]⟩
  intro Z hZ hg y hy
  obtain ⟨z,rfl⟩ := e.surjective y
  apply hd _ (closed_over (E := E) hZ) _ z
  · obtain ⟨n,hn⟩ := hy
    exact ⟨n,e.injective (by rw [map_pow,map_one,hn])⟩
  intro g
  change e _ ∈ Z
  rw [map_mul,map_mul,map_inv]
  exact hg _

end Incidence

def SplitRegular (p : ℕ) (G : AffineGroup K A) (E L : Type)
    [Field E] [Field L] [Algebra K E] [Algebra E L] : Prop :=
  ∃ (B C : Type) (_ : CommRing B) (_ : Algebra E B) (_ : CommRing C) (_ : Algebra E C)
    (H : AffineGroup E B) (N : AffineGroup E C)
    (i : N.Hom (G.extendField E)) (j : H.Hom (G.extendField E)) (x : N.Point L),
    Incidence.Regular p i j x

variable [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A] [IsAlgClosed L]

theorem SplitRegular.data (d : SplitRegular p G E L) (hs : SmoothConnected G) :
    SplitBorel p G E ∧ DenseClass p G L := by
  let := charP_of_injective_algebraMap (algebraMap K E).injective p
  obtain ⟨B,C,_,_,_,_,H,N,i,j,x,b⟩ := d
  exact ⟨⟨B,C,_,_,_,_,H,N,i,j,b.borel (hs.extend E)⟩,
    b.dense.restrict ((b.upper.power L x).map i)⟩

variable [Algebra.FiniteType K B] [FiniteDimensional K E] [IsGalois K E]

theorem Cover.formula_regular (h : Cover π) (hs : SmoothConnected H) (d : SplitRegular p H E L)
    (hg : Generated p H L)
    (hf : Depth.GoodFibre L ((L ⊗[K] B) ⧸ traceIdeal (H.extendField L))) :
    h.Formula p := by
  obtain ⟨b,hd⟩ := d.data hs
  exact h.formula_of_characters hs b hg hd hf

end PhaseTwo.ManuscriptPicard.Unipotent
