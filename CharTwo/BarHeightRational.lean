import CharTwo.BarHeightAction

/-!
# Equivariance of the height comparison on all test algebras

The prescribed action on the Cartan algebra is ordinary left translation
of each regular section. Its coefficient formula extends from leading
terms to all finite sums. Both actions are rational and uniquely specified.
-/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {F : G.Flag} [Infinite K] (d : F.Data) (X : G.AlgebraAction B)

def Translates (Z : G.AlgebraAction d.Cartan) : Prop :=
  ∀ (g : G.Point K) (z : d.Cartan) (i : d.Λ) (y : G.Point K),
    (Z.act g z).val.coeff i y = z.val.coeff i (g⁻¹*y)

theorem translates_unique (hd : G.separating) {Y Z : G.AlgebraAction d.Cartan}
    (h : d.Translates Y) (k : d.Translates Z) : Y.ρ = Z.ρ := by
  apply AlgebraAction.ext_points hd
  intro g
  apply AlgHom.ext
  intro z
  exact Subtype.ext (AddMonoidAlgebra.ext (Finsupp.ext fun i => funext fun y =>
    (h g z i y).trans (k g z i y).symm))

def sectionValue (i : d.Λ) (y : G.Point K) : d.Cartan →ₗ[K] K where
  toFun z := z.val.coeff i y
  map_add' z w := by
    change (z.val+w.val).coeff i y = _
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
    rfl
  map_smul' c z := by
    change (c • z.val).coeff i y = _
    rw [AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply]
    rfl

variable {d X}

set_option maxHeartbeats 550000 in
theorem HeightIso.rational (e : d.HeightIso X) (hd : G.separating) :
    ∃ (Y : G.AlgebraAction (d.GrW X)) (Z : G.AlgebraAction d.Cartan),
      (d.heightFiltration X).Induced X Y ∧ d.Translates Z ∧ Y.Equivariant Z e.equiv.toAlgHom := by
  let J := d.heightFiltration X
  have hs (m : ℤ) (b : B) (hb : b ∈ J.space m) (u : G.Dual) :
      X.rep.action u b ∈ J.space m := d.W_rational X.rep hd hb u
  obtain ⟨Z,hZ⟩ := J.induced_equiv (C := d.Cartan) X e.equiv hd hs
  obtain ⟨Y,hY⟩ := AlgebraAction.exists_of_injective (B := d.GrW X) (C := d.Cartan) Z e.equiv.toAlgHom
    e.equiv.injective (fun _ _ => e.equiv.surjective _)
  refine ⟨Y,Z,?_,?_,hY⟩
  · intro m x u
    refine ⟨hs m x.val x.property u,e.equiv.injective ?_⟩
    have hb := AlgebraAction.Equivariant.on_rep (X := Y) (Y := Z) (f := e.equiv.toAlgHom)
      hY u (J.term m x)
    exact hb.symm.trans (hZ m x u)
  · intro g z i y
    obtain ⟨z,rfl⟩ := e.equiv.surjective z
    change d.sectionValue i y (Z.act g (e.equiv z)) = d.sectionValue i (g⁻¹*y) (e.equiv z)
    induction z using J.induction with
    | zero => rw [map_zero,map_zero,map_zero,map_zero]
    | add z w hz hw => rw [map_add,map_add,map_add,map_add,hz,hw]
    | hom m x =>
      have he : Z.act g (e.equiv (J.term m x)) =
          e.equiv (d.leading X m (X.act g x.val) (d.W_act X x.property g)) := by
        rw [Z.act_apply,hZ]
        apply congrArg e.equiv
        apply congrArg (J.term m)
        exact Subtype.ext (X.act_apply g _).symm
      exact (congrArg (d.sectionValue i y) he).trans (e.action m x.val x.property g i y)

end
end CharTwo.AffineGroup.Flag.Data

#print axioms CharTwo.Increasing.induced_exists
#print axioms CharTwo.AffineGroup.Flag.Data.HeightIso.rational
