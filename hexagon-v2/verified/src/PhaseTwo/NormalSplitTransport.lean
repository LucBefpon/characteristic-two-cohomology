import PhaseTwo.NormalSplitNormalize

/-! # Transport and literal split intermediate algebras -/

noncomputable section
namespace PhaseTwo.NormalSplit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K L A B U : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing U] [Algebra L U]
    {G : AffineGroup K A} {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction U}
    {F : (G.extendField L).Flag} {d : F.Data} {σ : (splitTorus K F.rank).Hom G}
    {f : B →+* U} (hb : Scalar.Extends K L f)
    (hx : ∀ b, Y.ρ (f b) = hb.coactionMap A (X.ρ b))
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)

open GaloisFiltration CharTwo.AffineGroup.AlgebraAction
variable [Infinite L] {C : Type} [CommRing C] [Algebra K C]
    {V : G.AlgebraAction C} {e : B ≃ₐ[K] C}

def Series.pull (he : RationalIso X V e) (J : Series d V) : Series d X := by
  let S := fun n => (J.stage n).comap e.toLinearMap
  have hv (u : G.Dual) (x : B) : V.rep.action u (e x) = e (X.rep.action u x) :=
    equivariant_action.mp he.forward u x
  have hS : ∀ n, X.rep.CoeffStable (S n) := by
    intro n u x hx
    change e (X.rep.action u x) ∈ J.stage n
    rw [← hv]
    exact J.stable n u _ hx
  refine ⟨S,?_,fun _ _ h _ hx => J.mono h hx,fun x => J.exhaustive (e x),hS,?_⟩
  · apply bot_unique
    intro x hx
    change e x ∈ J.stage 0 at hx
    rw [J.zero,Submodule.mem_bot] at hx
    exact e.injective (hx.trans (map_zero e).symm)
  intro n
  rcases J.factor n with ⟨h,_⟩ | ⟨a,ha,⟨v⟩⟩
  · exact Or.inl ⟨congrArg (fun T : Submodule K C => T.comap e.toLinearMap) h,hS _⟩
  let l : S (n+1) →ₗ[K] J.stage (n+1) :=
    { toFun x := ⟨e x.val,x.property⟩
      map_add' x y := Subtype.ext (map_add e x.val y.val)
      map_smul' t x := Subtype.ext (map_smul e t x.val) }
  refine Or.inr ⟨a,ha,⟨⟨fun _ hx => v.le hx,hS _,v.map.comp l,?_,fun x => v.ker (l x),?_⟩⟩⟩
  · intro z
    obtain ⟨y,rfl⟩ := v.onto z
    obtain ⟨x,hx⟩ := e.surjective y.val
    let x' : S (n+1) := ⟨x,show e x ∈ J.stage (n+1) from hx.symm ▸ y.property⟩
    exact ⟨x',congrArg v.map (show l x' = y from Subtype.ext hx)⟩
  intro u x
  exact (congrArg (fun z => (v.map z).val) (Subtype.ext (hv u x.val).symm)).trans (v.act u (l x))

def Intermediate (d : F.Data) (X : G.AlgebraAction B) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (Y : G.AlgebraAction R) (i : B →ₐ[K] R),
    Rep.Intermediate X Y i ∧ Nonempty (Series d Y)

def SubalgebraGood (d : F.Data) (V : G.AlgebraAction C) (i : B →ₐ[K] C) : Prop :=
  ∃ S : Subalgebra K C, i.range ≤ S ∧ ∃ Y : G.AlgebraAction S,
    Y.Equivariant V S.val ∧ Nonempty (Series d Y)

theorem top_good (i : B →ₐ[K] C) (J : Series d V) : SubalgebraGood d V i := by
  let S := (⊤ : Subalgebra K C)
  obtain ⟨Y,hY⟩ := exists_of_injective V S.val Subtype.val_injective
    (fun _ _ => ⟨⟨_,trivial⟩,rfl⟩)
  exact ⟨S,le_top,Y,hY,⟨J.pull (rationalIso_of_equivariant
    (e := (Subalgebra.topEquiv : S ≃ₐ[K] C)) hY)⟩⟩

end PhaseTwo.NormalSplit
