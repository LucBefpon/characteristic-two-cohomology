import PhaseTwo.IsotypicStarEliminate
import PhaseTwo.IsotypicStarInduced

/-! # A geometric equivariant map preserves entire isotypic cells across arbitrary charts -/
namespace PhaseTwo.IsotypicStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

open GroundFiltration Isotypic
variable {E B N L : Type} [Field E] [CharP E 2] [CommRing B] [Algebra E B]
    [AddCommGroup N] [Module E N] {G : AffineGroup E B}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {ρ : (splitTorus E F.rank).Hom G.frobeniusTwist}
    {W : G.frobeniusTwist.Representation N} {m : ℤ} {c : F.P → ℕ}
    {s : Split d W m c}

variable {D A O : Type} [Field D] [CharP D 2] [Algebra D L]
    [CommRing A] [Algebra D A] [AddCommGroup O] [Module D O]
    {J : AffineGroup D A} {Z : J.frobeniusTwist.Representation O}
    {F' : (J.extendField L).Flag} {d' : F'.Data} {c' : F'.P → ℕ}
    {ρ' : (splitTorus D F'.rank).Hom J.frobeniusTwist} {s' : Split d' Z m c'}
    [Algebra.FiniteType E B] [Algebra.FiniteType D A] [CharP L 2]
    (r : G.Reductive) (r' : J.Reductive)
    (hs : UpperField.Matches F ρ) (hs' : UpperField.Matches F' ρ')
    (q : (G.extendField L).Isomorphism (J.extendField L))
    (T : (L ⊗[E] N) →ₗ[L] L ⊗[D] O)
    (h : ∀ y x, T (test W L y x) = test Z L (q.hom.point y) (T x))
include r r' hs hs' h

theorem component_zero (i : s.support) (j : s'.support)
    (hn : q.pullWeights (r'.extendField L) F F' j.val ≠ i.val)
    (k : Fin (c i.val)) (l : Fin (c' j.val)) (x : L ⊗[E] GroundSection.induced d i.val) :
    (entry s' j l).baseChange L (T ((insert s r hs i k).baseChange L x)) = 0 := by
  let U := ((entry s' j l).baseChange L).comp (T.comp ((insert s r hs i k).baseChange L))
  have hz : U = 0 := by
    apply induced_cross_zero r r' hs hs' (label_test s i) (label_test s' j)
      q ((s.height _ i.property).trans (s'.height _ j.property).symm).le hn
    intro y z
    unfold U
    rw [LinearMap.comp_apply,LinearMap.comp_apply,insert_test,h,entry_test]
    rfl
  exact LinearMap.congr_fun hz x

theorem row_zero {i : s.support} (j : s'.support)
    (hn : q.pullWeights (r'.extendField L) F F' j.val ≠ i.val)
    {x : L ⊗[E] N} (hx : Row s i x) (l : Fin (c' j.val)) :
    (entry s' j l).baseChange L (T x) = 0 := by
  rw [← row_total s r hs hx,map_sum,map_sum]
  exact Finset.sum_eq_zero fun _ _ => component_zero r r' hs hs' q T h i j hn _ _ _

theorem row_preserved {i : s.support} {j : s'.support}
    (he : q.pullWeights (r'.extendField L) F F' j.val = i.val)
    {x : L ⊗[E] N} (hx : Row s i x) : Row s' j (T x) := by
  intro k hkj l
  exact row_zero r r' hs hs' q T h k
    (fun hk => hkj (Subtype.ext ((q.pullWeights _ F F').injective (hk.trans he.symm)))) hx l

theorem supported (s' : Split d' Z m c') (ht : Function.Injective T)
    (i : s.support) :
    ∃ j : s'.support, q.pullWeights (r'.extendField L) F F' j.val = i.val := by
  obtain ⟨x,hx,hn,_⟩ := row_highest s r hs i
  by_contra! he
  apply hn
  apply ht
  apply entry_ext s'
  intro j l
  rw [map_zero,map_zero]
  exact row_zero r r' hs hs' q T h j (he j) hx l

end
end PhaseTwo.IsotypicStar
