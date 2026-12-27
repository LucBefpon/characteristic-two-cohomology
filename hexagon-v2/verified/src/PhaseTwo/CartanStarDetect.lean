import PhaseTwo.CartanStarProjection

/-! # Detection of a Cartan coordinate by one nonzero highest weight vector -/
namespace PhaseTwo.CartanStar
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

open Algebra.TensorProduct WeightBlock
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {G : AffineGroup K A}
variable {E L : Type} [Field E] [Algebra K E] [Field L] [Algebra K L]
    [Algebra E L] [IsScalarTower K E L]
variable [CharP E 2] [CharP L 2] [IsAlgClosed L] [Algebra.FiniteType K A]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    {X : G.AlgebraAction R} {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
    (u : WeightBlock.Chart X J P d) (red : G.Reductive)
    {ρ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist}
    (hs : UpperField.Matches F ρ)

include red hs

theorem geometric_diagonal (i : d.Λ) (T : Module.End L (L ⊗[K] R))
    (he : ∀ g x, test X L g (T x) = T (test X L g x))
    (hJ : ∀ m x, x ∈ (J m).baseChange L → T x ∈ (J m).baseChange L) :
    ∃ c : L, ∀ z, geometricProjection u i (T z) = c • geometricProjection u i z := by
  let e := cancelBaseChange K E L L R
  let S : Module.End L (L ⊗[E] (E ⊗[K] R)) :=
    e.symm.toLinearMap.comp (T.comp e.toLinearMap)
  have hS (x) : cancelBaseChange K E L L R (S x) = T (cancelBaseChange K E L L R x) :=
    e.apply_symm_apply _
  have hT (g x) : test (HeightField.action E X) L g (S x) =
      S (test (HeightField.action E X) L g x) := by
    obtain ⟨g,rfl⟩ := ((G.towerIso E L).points L).surjective g
    apply e.injective
    change cancelBaseChange K E L L R
      (test _ L ((G.towerIso E L).hom.point g) (S x)) = cancelBaseChange K E L L R (S
        (test _ L ((G.towerIso E L).hom.point g) x))
    rw [cancel_test,hS,hS,cancel_test,he]
  have hD (m x) (hx : x ∈ ((J m).baseChange E).baseChange L) :
      S x ∈ ((J m).baseChange E).baseChange L := by
    rw [← cancel_space,hS]
    exact hJ _ _ ((cancel_space _ _).mpr hx)
  obtain ⟨c,hc⟩ := diagonal_tower u red hs i S hT hD
  refine ⟨c,fun z => ?_⟩
  obtain ⟨z,rfl⟩ := (cancelBaseChange K E L L R).surjective z
  rw [← hS,geometric_apply,geometric_apply,hc,map_smul]

/-- If two such endomorphisms agree on one nonzero vector in a summand,
their entire rows for that summand agree. -/
theorem detect (i : d.Λ) {x : L ⊗[K] R}
    (hx : geometricProjection u i x = x) (hn : x ≠ 0)
    (S T : Module.End L (L ⊗[K] R))
    (hS : ∀ g y, test X L g (S y) = S (test X L g y))
    (hT : ∀ g y, test X L g (T y) = T (test X L g y))
    (hSJ : ∀ m y, y ∈ (J m).baseChange L → S y ∈ (J m).baseChange L)
    (hTJ : ∀ m y, y ∈ (J m).baseChange L → T y ∈ (J m).baseChange L)
    (he : S x = T x) (y : L ⊗[K] R) :
    geometricProjection u i (S y) = geometricProjection u i (T y) := by
  obtain ⟨a,ha⟩ := geometric_diagonal u red hs i S hS hSJ
  obtain ⟨b,hb⟩ := geometric_diagonal u red hs i T hT hTJ
  have h := congrArg (geometricProjection u i) he
  rw [ha,hb,hx] at h
  rw [ha,hb,smul_left_injective L hn h]

theorem geometric_highest (i : d.Λ) :
    ∃ x : L ⊗[K] R, geometricProjection u i x = x ∧ x ≠ 0 ∧
      ∀ t, test X L ((G.towerIso E L).inv.point (F.T.τ t)) x =
        (character i.val t : L)^2 • x := by
  obtain ⟨x,hx,hp,hn⟩ := highest u.iso (red.extendField E) hs i
  let z := (1:L) ⊗ₜ[E] x
  refine ⟨cancelBaseChange K E L L R z,?_,?_,fun t => ?_⟩
  · unfold z
    rw [geometric_apply,LinearMap.baseChange_tmul,hp]
  · intro he
    apply hn
    apply GaloisProjection.one_injective (K := E) L
    apply (cancelBaseChange K E L L R).injective
    exact he.trans (by simp only [TensorProduct.tmul_zero,map_zero])
  rw [← cancel_test,(G.towerIso E L).hom_point,test_apply,
    (geometric_test u.factor hs i.val z).mp
      (Submodule.tmul_mem_baseChange_of_mem _ hx) t,map_smul]

theorem geometric_top (i : d.Λ) {a : F.P} (hh : d.height i.val ≤ d.height a)
    {x : L ⊗[K] R} (hp : geometricProjection u i x = x) (hn : x ≠ 0)
    (hx : ∀ t, test X L ((G.towerIso E L).inv.point (F.T.τ t)) x =
      (character a t : L)^2 • x) : a = i.val := by
  obtain ⟨x,rfl⟩ := (cancelBaseChange K E L L R).surjective x
  rw [geometric_apply] at hp
  apply geometric_highest_unique u.iso u.factor (red.extendField E) hs i hh _
    ((cancelBaseChange K E L L R).injective hp) (fun h => hn (by rw [h,map_zero]))
  intro t
  have ht := hx t
  rw [← cancel_test,(G.towerIso E L).hom_point,← map_smul] at ht
  exact (cancelBaseChange K E L L R).injective ht

end
end PhaseTwo.CartanStar
