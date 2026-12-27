import PhaseTwo.GaloisFiltrationData

/-! # Equivariant surjections from the actual stages, over all test algebras -/

noncomputable section
namespace PhaseTwo.GaloisFiltration
open CharTwo CharTwo.AffineGroup HeightKernel
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 580000

variable {K A M N : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {H : AffineGroup K A} {V : H.Representation M} {W : H.Representation N}
    {B : Submodule K N} {P Q T : Submodule K M}

/-- The target is a specified subrepresentation, with the action inherited from W. -/
structure Factor (V : H.Representation M) (W : H.Representation N)
    (P Q : Submodule K M) (B : Submodule K N) where
  le : P ≤ Q
  stable : V.CoeffStable Q
  map : Q →ₗ[K] B
  onto : Function.Surjective map
  ker : ∀ x : Q, map x = 0 ↔ x.val ∈ P
  act : ∀ u (x : Q), (map ⟨V.action u x.val,stable u _ x.property⟩).val =
    W.action u (map x).val

variable (f : Factor V W P Q B)
include f

theorem Factor.inside : V.CoeffStable P := by
  intro u x hx
  let y : Q := ⟨x,f.le hx⟩
  apply (f.ker ⟨V.action u x,f.stable u x y.property⟩).mp
  apply Subtype.ext
  rw [f.act u y,(f.ker y).mpr hx,Submodule.coe_zero,map_zero]

theorem Factor.target : W.CoeffStable B := by
  intro u x hx
  obtain ⟨y,hy⟩ := f.onto ⟨x,hx⟩
  have e := f.act u y
  rw [hy] at e
  exact e ▸ (f.map ⟨_,f.stable u _ y.property⟩).property

theorem Factor.rational :
    ∃ (X : H.Representation P) (Y : H.Representation Q) (Z : H.Representation B),
      X.TestMap V P.subtype ∧ Y.TestMap V Q.subtype ∧ Z.TestMap W B.subtype ∧
      UniversalExact X Y Z (Submodule.inclusion f.le) f.map := by
  obtain ⟨X,hX⟩ := V.induce P.subtype P.subtype_injective fun u x => by
    rw [Submodule.range_subtype]
    exact f.inside u _ x.property
  obtain ⟨Y,hY⟩ := V.induce Q.subtype Q.subtype_injective fun u x => by
    rw [Submodule.range_subtype]
    exact f.stable u _ x.property
  obtain ⟨Z,hZ⟩ := W.induce B.subtype B.subtype_injective fun u x => by
    rw [Submodule.range_subtype]
    exact f.target u _ x.property
  have hx := (Bar.FiniteGroup.intertwines_all _ _ _).mp hX
  have hy := (Bar.FiniteGroup.intertwines_all _ _ _).mp hY
  have hz := (Bar.FiniteGroup.intertwines_all _ _ _).mp hZ
  refine ⟨X,Y,Z,(Representation.intertwines_test _ _ _).mp hX,
    (Representation.intertwines_test _ _ _).mp hY,(Representation.intertwines_test _ _ _).mp hZ,
    universal_exact ?_ ?_ (Submodule.inclusion_injective _) ?_ f.onto⟩
  · apply (Representation.intertwines_test _ _ _).mp
    apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
    intro u x
    exact Subtype.ext ((hy u _).symm.trans (hx u x))
  · apply (Representation.intertwines_test _ _ _).mp
    apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
    intro u x
    exact Subtype.ext ((hz u _).symm.trans ((f.act u x).symm.trans
      (congrArg (fun y : Q => (f.map y).val) (Subtype.ext (hy u x)))))
  rw [LinearMap.exact_iff,Submodule.range_inclusion]
  exact Submodule.ext f.ker

/-- The ordinary linear isomorphism on the successive quotient. -/
def Factor.quotient :
    (Q ⧸ (P.comap Q.subtype)) ≃ₗ[K] B :=
  (Submodule.quotEquivOfEq _ _ (show P.comap Q.subtype = f.map.ker from
    Submodule.ext fun x => (f.ker x).symm)).trans (LinearMap.quotKerEquivOfSurjective f.map f.onto)

end PhaseTwo.GaloisFiltration
