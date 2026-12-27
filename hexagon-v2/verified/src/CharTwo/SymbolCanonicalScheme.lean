import CharTwo.SymbolCanonicalResolution

/-!
# Fixed generators over arbitrary base algebras

A choice of graded equivariant generator specifies the rational action
on the graded dual. In particular this generator is fixed after any
base extension, including base algebras with nilpotents.
-/
namespace CharTwo.Canonical
noncomputable section
open AffineGroup
open scoped TensorProduct
set_option autoImplicit false
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
  [CommRing S] [Algebra K S] {U : IndexedAlgebra K R ℤ} {V : IndexedAlgebra K S ℤ}
  {G : AffineGroup K A} {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {D : ℕ} {p : ℤ}

namespace Graded

def RationalShift (hx : Graded U X) (D : ℕ) (p : ℤ) : Prop :=
  ∃ (w : Omega U D p) (hw : Generates w)
    (Y : G.Representation (Omega U D p)),
    (∀ g x, Representation.onPoints Y g x = hx.omegaAction D p g x) ∧
    Y.coact w = w ⊗ₜ[K] (1 : A) ∧
    (∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S),
      Y.onTest S g (1 ⊗ₜ[K] w) = 1 ⊗ₜ[K] w) ∧
    ∀ i : ℤ, Module.Finite K (Omega U D (i+p)) ∧
      ∃ Z : G.Representation (Omega U D (i+p)),
      (∀ g x, Representation.onPoints Z g x = hx.omegaAction D (i+p) g x) ∧
      Representation.TestMap Z X.rep ((U.space i).subtype.comp (hw.equiv i).symm.toLinearMap)

theorem FixedGenerator.scheme {hx : Graded U X} (h : hx.FixedGenerator D p)
    (hf : ∀ i, Module.Finite K (U.space i))
    (hs : ∀ i (u : G.Dual) (a : U.space i), X.rep.action u a.val ∈ U.space i)
    (hd : G.separating) : hx.RationalShift D p := by
  obtain ⟨w,hw,hg,he⟩ := h.rational hf hs
  obtain ⟨Y,hY,_⟩ := (h.unique_rational hf hs hd p).2
  have hco : Y.coact w = w ⊗ₜ[K] (1 : A) := by
    apply hd.tensor
    intro g
    rw [Bar.FiniteGroup.slice_simple,show g.eval.toLinearMap 1 = 1 from map_one g.eval,one_smul]
    exact (hY g w).trans (hg g)
  refine ⟨w,hw,Y,hY,hco,?_,fun i => ?_⟩
  · intro S _ _ g
    rw [Representation.onTest_tmul,hco,Representation.specialize_tmul,one_smul,
      show g.eval.toLinearMap 1 = 1 from map_one g.eval]
  obtain ⟨hf,Z,hZ,hc⟩ := he i
  exact ⟨hf,Z,hZ,(Representation.intertwines_test _ _ _).mp hc⟩

theorem RationalShift.fixed {hx : Graded U X} (h : hx.RationalShift D p) :
    hx.FixedGenerator D p := by
  obtain ⟨w,hw,Y,hY,hco,_⟩ := h
  refine ⟨w,hw,fun g => ?_⟩
  rw [← hY]
  change Bar.FiniteGroup.slice g.eval.toLinearMap (Y.coact w) = w
  rw [hco,Bar.FiniteGroup.slice_simple,show g.eval.toLinearMap 1 = 1 from map_one g.eval,one_smul]

end Graded

theorem GradingEquiv.rational_shift (d : GradingEquiv U V) (hx : Graded U X)
    (hy : Graded V Y) (h : X.Equivariant Y d.e.toAlgHom)
    (hw : hx.FixedGenerator D p) (hf : ∀ i, Module.Finite K (U.space i))
    (hs : ∀ i (u : G.Dual) (a : U.space i), X.rep.action u a.val ∈ U.space i)
    (hd : G.separating) : hy.RationalShift D p :=
  ((d.equivariant_shift hx hy h D p).mpr hw).scheme (d.part_finite hf) (d.part_stable h hs) hd

def GradingEquiv.RationalComparison (d : GradingEquiv U V)
    (hx : Graded U X) (hy : Graded V Y) (D : ℕ) (j : ℤ) : Prop :=
  ∃ (Z : G.Representation (Omega U D j))
    (B : G.Representation (Omega V D j)),
    (∀ g x, Representation.onPoints Z g x = hx.omegaAction D j g x) ∧
    (∀ g x, Representation.onPoints B g x = hy.omegaAction D j g x) ∧
    Representation.TestMap Z B (d.omegaEquiv D j).toLinearMap ∧
    Representation.TestMap B Z (d.omegaEquiv D j).symm.toLinearMap

theorem GradingEquiv.rational_comparison (d : GradingEquiv U V) (hx : Graded U X)
    (hy : Graded V Y) (h : X.Equivariant Y d.e.toAlgHom)
    (hw : hx.FixedGenerator D p) (hf : ∀ i, Module.Finite K (U.space i))
    (hs : ∀ i (u : G.Dual) (a : U.space i), X.rep.action u a.val ∈ U.space i)
    (hd : G.separating) (j : ℤ) : d.RationalComparison hx hy D j := by
  obtain ⟨Z,hZ,_⟩ := (hw.unique_rational hf hs hd j).2
  have hw' := (d.equivariant_shift hx hy h D p).mpr hw
  obtain ⟨B,hB,_⟩ := (hw'.unique_rational (d.part_finite hf) (d.part_stable h hs) hd j).2
  have hr : Y.Equivariant X d.symm.e.toAlgHom := AlgebraAction.Equivariant.reverse (e := d.e) h
  exact ⟨Z,B,hZ,hB,
    (Representation.intertwines_test _ _ _).mp (d.intertwines hx hy h hd hZ hB),
    (Representation.intertwines_test _ _ _).mp (d.symm.intertwines hy hx hr hd hB hZ)⟩

end
end CharTwo.Canonical
