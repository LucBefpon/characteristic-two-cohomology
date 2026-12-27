import PhaseTwo.NormalOrbitCross

/-! # Intertwiners, changes of coordinates and the fate of each row -/

noncomputable section
namespace PhaseTwo.NormalOrbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {E C N L : Type} [Field E] [CommRing C] [Algebra E C]
    [AddCommGroup N] [Module E N] {G : AffineGroup E C}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {W : G.Representation N} {m : ℤ}
open HeightKernel Isotypic GaloisLayer NormalSplit

variable {ρ : (splitTorus E F.rank).Hom G} (s : Split d W m)

theorem put_test (i : s.support) (y : (G.extendField L).Point L)
    (x : L ⊗[E] induced d i.val.val) : (s.cells.put i 0).baseChange L
      (test (s.cells.act i) L y x) = test W L y ((s.cells.put i 0).baseChange L x) := by
  have h : (s.cells.act i).Intertwines W (s.cells.put i 0) :=
    (Bar.FiniteGroup.intertwines_all _ _ _).mpr (s.cells.put_action _ _)
  exact ((Representation.intertwines_test _ _ _).mp h L _ x).symm

theorem row_total {i : s.support} {x : L ⊗[E] N} (hx : Row s i x) :
    (s.cells.put i 0).baseChange L ((s.read i).baseChange L x) = x := by
  apply entry_ext s
  intro j
  by_cases hj : j = i
  · subst j
    have hp : (s.read i).comp (s.cells.put i 0) = LinearMap.id := LinearMap.ext (s.cells.read_put i 0)
    rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,hp,LinearMap.baseChange_id,LinearMap.id_apply]
  have hz : (s.read j).comp (s.cells.put i 0) = 0 := LinearMap.ext (s.cells.read_other hj 0 0)
  rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,hz,LinearMap.baseChange_zero,
    LinearMap.zero_apply,hx _ hj]

variable {s}
variable {D A O : Type} [Field D] [Algebra D L]
    [CommRing A] [Algebra D A] [AddCommGroup O] [Module D O]
    {J : AffineGroup D A} {Z : J.Representation O}
    {F' : (J.extendField L).Flag} {d' : F'.Data}
    {ρ' : (splitTorus D F'.rank).Hom J} {s' : Split d' Z m}
    [Algebra.FiniteType E C] [Algebra.FiniteType D A] [CharP L 2]
    (r : G.Reductive) (r' : J.Reductive)
    (hs : ∀ t, (ρ.scalarExtension L).point (UpperField.parameter E t) = F.T.τ t) (hs' : ∀ t, (ρ'.scalarExtension L).point (UpperField.parameter D t) = F'.T.τ t)
    (q : (G.extendField L).Isomorphism (J.extendField L))
    (T : (L ⊗[E] N) →ₗ[L] L ⊗[D] O)
    (h : ∀ y x, T (test W L y x) = test Z L (q.hom.point y) (T x))
include r r' hs hs' h

theorem row_zero {i : s.support} (j : s'.support)
    (hn : q.pullWeights (r'.extendField L) F F' j.val.val ≠ i.val.val)
    {x : L ⊗[E] N} (hx : Row s i x) :
    (s'.read j).baseChange L (T x) = 0 := by
  let U := ((s'.read j).baseChange L).comp (T.comp ((s.cells.put i 0).baseChange L))
  have hz : U = 0 := by
    apply induced_cross_zero r r' hs hs' (s.test i) (s'.test j)
      q ((s.height _ i.property).trans (s'.height _ j.property).symm).le hn
    intro y z
    unfold U
    rw [LinearMap.comp_apply,LinearMap.comp_apply,put_test,h,entry_test]
    rfl
  rw [← row_total s hx]
  exact LinearMap.congr_fun hz _

theorem row_preserved {i : s.support} {j : s'.support}
    (he : q.pullWeights (r'.extendField L) F F' j.val.val = i.val.val)
    {x : L ⊗[E] N} (hx : Row s i x) : Row s' j (T x) := by
  intro k hkj
  exact row_zero r r' hs hs' q T h k
    (fun hk => hkj (Subtype.ext (Subtype.ext ((q.pullWeights _ F F').injective (hk.trans he.symm))))) hx

theorem supported (s' : Split d' Z m) (ht : Function.Injective T)
    (i : s.support) :
    ∃ j : s'.support, q.pullWeights (r'.extendField L) F F' j.val.val = i.val.val := by
  obtain ⟨x,hx,hn,_⟩ := row_highest s r hs i
  by_contra! he
  apply hn
  apply ht
  apply entry_ext s'
  intro j
  rw [map_zero,map_zero]
  exact row_zero r r' hs hs' q T h j (he j) hx

end PhaseTwo.NormalOrbit
