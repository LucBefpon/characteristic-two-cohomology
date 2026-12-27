import PhaseTwo.SplitOpenImage
import CharTwo.SymbolTorusConjugateFamily
import CharTwo.VertexTorusStructure

/-! # A dense open of conjugates with separated torus weights -/

namespace PhaseTwo.SplitOpen
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 630000

variable {L A : Type} [Field L] [CommRing A] [Algebra L A] [IsAlgClosed L] [CharP L 2]
    [Algebra.FiniteType L A] {G : AffineGroup L A} {r : ℕ}

omit [CharP L 2] in
/-- Finite character separation by one function on the ambient group. -/
theorem split_test (T : G.Torus r) (S : Finset (Lattice r)) :
    ∃ b : A, (∃ t, (T.τ t).eval b ≠ 0) ∧
      ∀ t, (T.τ t).eval b ≠ 0 → Set.InjOn (fun i => (character i t : L)) (S : Set (Lattice r)) := by
  classical
  let := Algebra.FiniteType.isNoetherianRing L A
  let I := vanishIdeal (T.τ.range : Set (G.Point L))
  let _ : I.IsPrime := T.connected_points.prime
  choose c hc using T.character_regular
  let D := (S ×ˢ S).filter fun z => z.1 ≠ z.2
  let b := ∏ z ∈ D, (c z.1 - c z.2)
  refine ⟨b,?_,?_⟩
  · by_contra! h
    have hb : b ∈ I := by
      rintro _ ⟨u,rfl⟩
      exact h u
    obtain ⟨z,hz,he⟩ := Ideal.IsPrime.prod_mem_iff.mp hb
    obtain ⟨u,hu⟩ := Lattice.separate (K := L) (Finset.mem_filter.mp hz).2
    have ha := he (T.τ u) ⟨u,rfl⟩
    rw [map_sub,hc,hc,sub_eq_zero] at ha
    exact hu (Units.ext ha)
  intro t ht i hi j hj he
  by_contra hn
  apply ht
  rw [show b = _ from rfl,map_prod]
  have hm : (i,j) ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hn⟩
  exact Finset.prod_eq_zero hm (by rw [map_sub,hc,hc]; exact sub_eq_zero.mpr he)

theorem regular_test (T : G.Torus r) (S : Finset (Lattice r)) :
    ∃ b : A, (∃ t, (T.τ t).eval b ≠ 0) ∧ ∀ t, (T.τ t).eval b ≠ 0 →
      T.RegularAd t ∧ Set.InjOn (fun i => (character i t : L)) (S : Set (Lattice r)) := by
  classical
  obtain ⟨b,hb,h⟩ := split_test T (insert 0 (T.adSupport ∪ S))
  refine ⟨b,hb,fun t ht => ⟨?_,(h t ht).mono ?_⟩⟩
  · intro a x hw hn ha he
    apply ha
    apply h t ht (Finset.mem_insert_of_mem (Finset.mem_union_left _ (T.weight_mem hw hn)))
      (Finset.mem_insert_self _ _)
    exact he.trans (by simp only [character_zero,Units.val_one])
  intro i hi
  exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hi)

theorem contains_open (red : G.Reductive) {S : Set (G.Point L)} (hp : Parametrized S)
    (hd : ∀ z : A, (∀ x ∈ S, x.eval z = 0) → ∀ g : G.Point L, g.eval z = 0) :
    ∃ a : A, a ≠ 0 ∧ ∀ y : G.Point L, y.eval a ≠ 0 → y ∈ S := by
  let := red.domain
  obtain ⟨R,_,_,_,p,hm,he⟩ := hp.reduced
  have hi : Function.Injective p.eval := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact G.separating_of_smooth red.smooth fun g => (hd x ((he x).mp hx) g).trans (map_zero _).symm
  obtain ⟨a,ha,h⟩ := image p.eval hi
  refine ⟨a,ha,fun y hy => ?_⟩
  obtain ⟨f,hf⟩ := h y.eval hy
  exact (show Point.extend f p = y from Point.ext hf) ▸ hm f

theorem conjugate_open (red : G.Reductive) (T : G.Torus r) {b : A} {t : TorusPoints L r}
    (hb : (T.τ t).eval b ≠ 0) (ht : T.RegularAd t) :
    ∃ a : A, a ≠ 0 ∧ ∀ y : G.Point L, y.eval a ≠ 0 →
      y ∈ conjugatePatch ⊤ (T.central ⊤) b := by
  have hc : G.Closed ((⊤ : Subgroup (G.Point L)) : Set (G.Point L)) :=
    fun _ hn => (hn (Subgroup.mem_top _)).elim
  apply contains_open red (conjugatePatch_parametrized hc (T.central_closed hc) b)
  intro z hz g
  exact conjugatePatch_dense red.smooth (red.connected L) (T.central_connected ⊤)
    (T.central_le _) (T.le_central le_top ⟨t,rfl⟩) hb (ht.tangent hc (red.connected L) le_top)
    hz g (Subgroup.mem_top _)

end
end PhaseTwo.SplitOpen
