import RealizationComparison
import CharTwo.SymbolPairRepresentations

/-! # Compatibility with the release's scheme-level comparison API

The contravariant character map is fixed, including on the centre.
The alignment constructor in SymbolPairConjugacy uses characteristic
two. Here the two supplied matches specify the chart directly.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Comparison
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice Realization
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {L B : Type} [Field L] [CommRing B] [Algebra L B] {H : AffineGroup L B}
  {D : H.Flag} {E : D.Data}
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} (e : Match d E)
variable {C : Type} [CommRing C] [Algebra L C] {H' : AffineGroup L C}
  {D' : H'.Flag} {E' : D'.Data} (e' : Match d E')

theorem pull_torus (t : TorusPoints L F.rank) :
    pullPoints L (e'.wt.symm.trans e.wt).toLinearMap (torusMap e t) = torusMap e' t := by
  have he (a : D'.P) :
      character a (pullPoints L (e'.wt.symm.trans e.wt).toLinearMap (torusMap e t)) =
      character a (torusMap e' t) := by
    obtain ⟨b,rfl⟩ := e'.wt.surjective a
    rw [character_pull,LinearEquiv.coe_coe,LinearEquiv.trans_apply,
      e'.wt.symm_apply_apply,transported_char,transported_char]
  funext j
  simpa only [character_unit] using he (unitVector j)

variable (i : H.Isomorphism H')
  (h : ∀ t : TorusPoints L F.rank, i.hom.point (D.T.τ (torusMap e t)) = D'.T.τ (torusMap e' t))
include h in
theorem chart
    (hp : ∀ x : H.Point L, x ∈ D.plus ↔ i.hom.point x ∈ D'.plus)
    (hm : ∀ x : H.Point L, x ∈ D.minus ↔ i.hom.point x ∈ D'.minus) :
    ∃ c : i.Alignment D D', ∀ a : F.P, c.e (e'.wt a) = e.wt a := by
  refine ⟨⟨⟨?_,?_,e'.wt.symm.trans e.wt,?_,?_⟩⟩,?_⟩
  · ext y
    rw [← i.hom_point y,i.move_plus,← hp]
  · ext y
    rw [← i.hom_point y,i.move_minus,← hm]
  · intro t
    obtain ⟨t,rfl⟩ := (torusMap e).surjective t
    rw [i.move_τ,h,pull_torus]
  · intro t
    obtain ⟨t,rfl⟩ := (torusMap e').surjective t
    change _ = i.hom.point (D.T.τ (pullPoints L (e.wt.symm.trans e'.wt).toLinearMap _))
    rw [pull_torus,h]
  intro a
  exact congrArg e.wt (e'.wt.symm_apply_apply a)

variable {M : Type} [AddCommGroup M] [Module L M] (V : H.Representation M)
variable {N : Type} [AddCommGroup N] [Module L N] (W : H'.Representation N)

theorem pair_intertwines (sep : H.separating) (u : M ≃ₗ[L] N)
    (hu : V.Intertwines (W.pullAlong i.hom) u.toLinearMap) : i.Intertwines V W u.symm := by
  intro x y
  apply u.injective
  rw [u.apply_symm_apply,← pull_action]
  exact ((Representation.intertwines_points sep _ _ _).mp hu x (u.symm y)).symm.trans
    (congrArg ((W.pullAlong i.hom).onPoints x) (u.apply_symm_apply y))

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (red : G.Reductive)
variable [CharZero L] [IsAlgClosed L] [Algebra.FiniteType L B] [IsDomain B]
  [Algebra.FiniteType L C] [IsDomain C]
open scoped TensorProduct
include red

theorem aligned_comparison : ∃ (k : H.Isomorphism H') (c : k.Alignment D D'),
    (∀ a : F.P, c.e (e'.wt a) = e.wt a) ∧
    (∀ a ∈ d.roots, c.co (E'.coroot (e'.wt a)) = E.coroot (e.wt a)) ∧
    (∀ a : D'.P, E.degree (c.e a) = E'.degree a ∧ (c.e a ∈ E.Λ ↔ a ∈ E'.Λ)) ∧
    ∀ {M : Type} [AddCommGroup M] [Module L M] {N : Type} [AddCommGroup N] [Module L N]
        (V : H.Representation M) (W : H'.Representation N) (v : M) (w : N) (a : F.P),
      Highest E V (e.wt a) v → SimpleAction V.onPoints →
      Highest E' W (e'.wt a) w → SimpleAction W.onPoints →
      ∃ u : N ≃ₗ[L] M, k.Intertwines V W u ∧ u w = v ∧
        (∀ b : F.P, ∀ x, u x ∈ E.schemeWeight V (e.wt b) ↔ x ∈ E'.schemeWeight W (e'.wt b)) ∧
        (∀ (R : Type) [CommRing R] [Algebra L R] (y : H.Point R) (x : R ⊗[L] N),
          V.onTest R y (u.toLinearMap.baseChange R x) =
            u.toLinearMap.baseChange R (W.onTest R (k.hom.point y) x)) := by
  obtain ⟨k,hk,hp,hm,_,_,hn⟩ := matched_comparison e e' red
  obtain ⟨c,hc⟩ := chart e e' k hk hp hm
  refine ⟨k,c,hc,?_,?_,?_⟩
  · intro a ha
    rw [← c.coroot E E' ((e'.positive _).mpr ha),hc]
  · intro b
    obtain ⟨a,rfl⟩ := e'.wt.surjective b
    have hr := (d.index_geometry red).1
    rw [hc,e.degree hr,e'.degree hr,e.lambda_iff red (e.targetGeometry red),
      e'.lambda_iff red (e'.targetGeometry red)]
    exact ⟨rfl,Iff.rfl⟩
  intro M _ _ N _ _ V W v w a hv hs hw ht
  obtain ⟨u,⟨hu,he,_⟩,_⟩ := hn V W v w a hv hs hw ht
  have sep := (e.targetGeometry red).separating
  have h := pair_intertwines k V W sep u hu
  refine ⟨u.symm,h,by rw [← he,u.symm_apply_apply],?_,fun R _ _ y x => h.test sep y x⟩
  intro b x
  rw [← hc b]
  exact c.scheme_weight E E' h _ x

#check @aligned_comparison
#print axioms chart
#print axioms pair_intertwines
#print axioms aligned_comparison
end PhaseTwo.Manuscript.Forms.Comparison
