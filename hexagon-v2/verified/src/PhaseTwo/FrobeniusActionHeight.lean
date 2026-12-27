import PhaseTwo.FrobeniusActionRings

/-!
# The height bound after untwisting

Degree m for the untwisted algebra is exactly degree 2m for the original
action. The original subspace is also the greatest one with this bound
stable under the factored action.
-/

noncomputable section
namespace PhaseTwo.FrobeniusAction
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B R S : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}
variable [Algebra.FiniteType K A] {F : G.Flag}

theorem height_greatest [Infinite K] (d : F.Data) (s : G.Smooth) (sep : G.separating)
    {X : G.AlgebraAction R} {U : G.frobeniusTwist.AlgebraAction R}
    (hx : X.Over U G.relativeFrobenius (AlgHom.id K R)) (m : ℤ) :
    IsGreatest {P : Submodule K R |
        (∀ u : G.frobeniusTwist.Dual, ∀ a ∈ P, U.rep.action u a ∈ P) ∧
        (∀ i : F.P, ∀ x ∈ P, x ∈ d.weight X.rep i → x ≠ 0 → d.height i ≤ m)}
      (d.W X.rep m) := by
  have hh := d.W_greatest sep X.rep m
  exact ⟨⟨(stable_iff s hx _).mpr hh.1.1,hh.1.2⟩,
    fun _ h => hh.2 ⟨(stable_iff s hx _).mp h.1,h.2⟩⟩

variable [IsAlgClosed K]

theorem derived_height (d : F.Data) (s : G.Smooth) (m : ℤ) :
    d.W (G.extUntwist s).rep m = Untwist.sub (d.W G.extAction.rep (2*m)) :=
  d.untwist_height G.extAction s ((G.extAction.frobenius_factor_iff s).mpr
    (G.extAction_frobenius s)) m

theorem bar_height (d : F.Data) (s : G.Smooth) (m : ℤ) :
    d.W (G.cupUntwist s).rep m = Untwist.sub (d.W G.cupAction.rep (2*m)) :=
  d.untwist_height G.cupAction s (G.cup_factors s) m

theorem tate_height (d : F.Data) (s : G.Smooth) (m : ℤ) :
    d.W (G.tateUntwist s).rep m = Untwist.sub (d.W G.tateAction.rep (2*m)) :=
  d.untwist_height G.tateAction s (G.tate_factors s) m

theorem derived_eig (d : F.Data) (s : G.Smooth) (x : G.FirstExt) (i : F.P) :
    Untwist.of K G.FirstExt x ∈ d.weight (G.extUntwist s).rep i ↔
      x ∈ d.weight G.extAction.rep (i+i) :=
  d.untwist_eig G.extAction s ((G.extAction.frobenius_factor_iff s).mpr
    (G.extAction_frobenius s)) x i

theorem tate_eig (d : F.Data) (s : G.Smooth) (x : G.T) (i : F.P) :
    Untwist.of K G.T x ∈ d.weight (G.tateUntwist s).rep i ↔
      x ∈ d.weight G.tateAction.rep (i+i) :=
  d.untwist_eig G.tateAction s (G.tate_factors s) x i

end PhaseTwo.FrobeniusAction
