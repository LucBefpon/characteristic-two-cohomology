import PhaseTwo.NormalSplitAction

/-! # Every split ground good filtration yields a geometric good filtration -/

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

open HeightField GaloisFiltration CharTwo.Symbol
variable {P Q : Submodule K B}

def unpack (L : Type) [Field L] [Algebra K L] (Q : Submodule K B) :
    Q.baseChange L ≃ₗ[L] L ⊗[K] Q :=
  (LinearEquiv.ofInjective (Q.subtype.baseChange L) (ABDimension.injective_subtype L Q)).symm

theorem unpack_val (x : Q.baseChange L) : Q.subtype.baseChange L (unpack L Q x) = x.val :=
  congrArg Subtype.val ((unpack L Q).symm_apply_apply x)

theorem unpack_inclusion (h : P ≤ Q) (x : Q.baseChange L) :
    unpack L Q x ∈ LinearMap.range ((Submodule.inclusion h).baseChange L) ↔
      x.val ∈ P.baseChange L := by
  have he (u : L ⊗[K] P) :
      Q.subtype.baseChange L ((Submodule.inclusion h).baseChange L u) =
        P.subtype.baseChange L u := by
    rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp]
    rfl
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,(he u).symm.trans ((congrArg _ hu).trans (unpack_val x))⟩
  rintro ⟨u,hu⟩
  exact ⟨u,ABDimension.injective_subtype L Q ((he u).trans (hu.trans (unpack_val x).symm))⟩

theorem unpack_act {V : G.Representation Q} (hv : V.TestMap X.rep Q.subtype)
    (g : (G.extendField L).Point L) (x y : Q.baseChange L)
    (he : y.val = (action L X).act g x.val) :
    unpack L Q y = V.onTest L (G.restrictPoint L L g) (unpack L Q x) := by
  apply ABDimension.injective_subtype L Q
  rw [unpack_val,he,base_act,← hv,unpack_val]

variable [Algebra.FiniteType K A] [CharP L 2] [IsAlgClosed L]

include hs in
theorem extend_factor (red : G.Reductive) {a : F.P}
    (v : Factor X.rep G.leftRegular.rep P Q (induced d a))
    (h : ∀ g, ∀ x ∈ Q.baseChange L, (action L X).act g x ∈ Q.baseChange L) :
    ∃ p : Q.baseChange L →ₗ[L] d.nabla a,
      Function.Surjective p ∧ (∀ x, p x = 0 ↔ x.val ∈ P.baseChange L) ∧
      ∀ g (x : Q.baseChange L),
        p ⟨(action L X).act g x.val,h g _ x.property⟩ = inducedAct d.weights a g (p x) := by
  obtain ⟨_,V,W,_,hv,hw,he⟩ := v.rational
  let w := v.map.baseChange L
  let e := sections_equiv hs red d a
  refine ⟨e.toLinearMap.comp (w.comp (unpack L Q).toLinearMap),?_,?_,?_⟩
  · exact e.surjective.comp ((he.test L).2.2.comp (unpack L Q).surjective)
  · intro x
    change e (w (unpack L Q x)) = 0 ↔ _
    rw [map_eq_zero_iff _ e.injective]
    exact ((he.test L).2.1 (unpack L Q x)).trans (unpack_inclusion v.le x)
  intro g x
  let y : Q.baseChange L := ⟨_,h g _ x.property⟩
  change sections d a (w (unpack L Q y)) = inducedAct d.weights a g (sections d a (w (unpack L Q x)))
  unfold w
  rw [unpack_act hv g x y rfl,← he.projection,sections_act hw]

include hs in
def Series.geometric (red : G.Reductive) (J : Series d X) :
    d.GoodFiltration (action L X) where
  stage n := (J.stage n).baseChange L
  zero := by rw [J.zero,Submodule.baseChange_bot]
  mono _ _ h := Submodule.baseChange_mono _ (J.mono h)
  exhaustive x := by
    induction x using TensorProduct.inductionOn with
    | tmul c x =>
      obtain ⟨n,hn⟩ := J.exhaustive x
      exact ⟨n,⟨c ⊗ₜ[K] (⟨x,hn⟩ : J.stage n),rfl⟩⟩
    | add x y hx hy =>
      obtain ⟨n,hn⟩ := hx
      obtain ⟨m,hm⟩ := hy
      exact ⟨max n m,Submodule.add_mem _
        (Submodule.baseChange_mono L (J.mono (le_max_left _ _)) hn)
        (Submodule.baseChange_mono L (J.mono (le_max_right _ _)) hm)⟩
  stable n g _ hx := NormalSplit.stable X (J.stable n) g hx
  factor n := by
    rcases J.factor n with ⟨h,_⟩ | ⟨a,ha,⟨v⟩⟩
    · exact Or.inl (congrArg (Submodule.baseChange L) h)
    exact Or.inr ⟨a,ha,extend_factor hs red v (fun g _ hx =>
      NormalSplit.stable X (J.stable _) g hx)⟩

end PhaseTwo.NormalSplit
