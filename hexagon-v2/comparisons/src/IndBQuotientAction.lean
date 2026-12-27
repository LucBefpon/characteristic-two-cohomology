import IndBFactors
import CharTwo.VertexUnipotentFixed

/-!
Each individual ground-field identification has a unique compatible
extension. The coaction on the literal successive quotient is uniquely
determined and its scalar extensions act by geometric translation.
-/
noncomputable section
namespace IndB.Borel
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A M N : Type} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] (i : N →ₗ[K] M)
  {G : AffineGroup K A} {F : G.Flag} [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]
  (d : F.Data) (red : G.Reductive) (a : F.P) (V : G.Representation M)
local notation "sep" => G.separating_of_smooth red.smooth

theorem unique_extension (e : (M ⧸ i.range) ≃ₗ[K] Sections d red a K)
    (h : ∀ (u : G.Point K) (x : M),
      e (i.range.mkQ (V.onPoints u x)) = H0.translate u (e (i.range.mkQ x))) :
    ∃! E : Factor d red a i V, E.iso = e := by
  let p := (ground d red a).symm.toLinearMap.comp (e.toLinearMap.comp i.range.mkQ)
  have hs : Function.Surjective p :=
    (ground d red a).symm.surjective.comp (e.surjective.comp i.range.mkQ_surjective)
  have he : Function.Exact i p := by
    intro x
    change (ground d red a).symm (e (i.range.mkQ x)) = 0 ↔ _
    rw [(ground d red a).symm.map_eq_zero_iff,e.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero i.range
  have hp : V.Intertwines (d.costandard red a) p := by
    apply (Representation.intertwines_points sep _ _ _).mpr
    intro u x
    apply (ground d red a).injective
    change ground d red a ((d.costandard red a).onPoints u
        ((ground d red a).symm (e (i.range.mkQ x)))) =
      ground d red a ((ground d red a).symm (e (i.range.mkQ (V.onPoints u x))))
    rw [ground_action,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,h]
    rfl
  refine ⟨toFactor i d red a V p he hs hp,?_,?_⟩
  · apply LinearEquiv.ext
    intro z
    obtain ⟨x,rfl⟩ := i.range.mkQ_surjective z
    change ground d red a (quotientEquiv i p he hs (i.range.mkQ x)) = _
    rw [quotientEquiv_mk]
    exact (ground d red a).apply_symm_apply _
  intro E hE
  apply (factorEquiv i d red a V).symm.injective
  apply Subtype.ext
  change ofFactor i d red a V E = ofFactor i d red a V (toFactor i d red a V p he hs hp)
  rw [ofFactor_toFactor]
  unfold ofFactor
  rw [hE]

/-- The canonical base-change map on the quotient itself. -/
def quotientBase (R : Type) [CommRing R] [Algebra K R] :
    ((R ⊗[K] M) ⧸ (i.baseChange R).range) ≃ₗ[R] R ⊗[K] (M ⧸ i.range) :=
  quotientEquiv (i.baseChange R) (i.range.mkQ.baseChange R)
    (Representation.exact_test R (fun _ => Submodule.Quotient.mk_eq_zero i.range)
      i.range.mkQ_surjective)
    (LinearMap.baseChange_surjective R i.range.mkQ_surjective)

omit [IsAlgClosed K] [CharP K 2] in
theorem quotientBase_mk (R : Type) [CommRing R] [Algebra K R] (x : R ⊗[K] M) :
    quotientBase i R ((i.baseChange R).range.mkQ x) = i.range.mkQ.baseChange R x :=
  quotientEquiv_mk _ _ _ _ x

variable {i d red a V}

theorem Factor.quotient_action (E : Factor d red a i V) :
    ∃! Q : G.Representation (M ⧸ i.range), V.Intertwines Q i.range.mkQ ∧
      ∀ (R : Type) [CommRing R] [Algebra K R] (u : G.Point R) (x : R ⊗[K] (M ⧸ i.range)),
        E.test R ((quotientBase i R).symm (Q.onTest R u x)) =
          H0.translate u (E.test R ((quotientBase i R).symm x)) := by
  have hs : V.CoeffStable i.range := by
    have hm (u : G.Point K) (x : M) (hx : x ∈ i.range) : V.onPoints u x ∈ i.range := by
      have hz : i.range.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero i.range).mpr hx
      apply (Submodule.Quotient.mk_eq_zero i.range).mp
      change i.range.mkQ (V.onPoints u x) = 0
      apply E.iso.injective
      rw [E.action,hz,map_zero,map_zero]
    exact fun u _ hx => Representation.stable_of_points sep V i.range hm hx u
  obtain ⟨Q,hQ⟩ := V.quotient_rep i.range hs
  refine ⟨Q,⟨hQ,?_⟩,?_⟩
  · intro R _ _ u x
    obtain ⟨y,rfl⟩ := LinearMap.baseChange_surjective R i.range.mkQ_surjective x
    rw [(Representation.intertwines_test _ _ _).mp hQ,←quotientBase_mk,←quotientBase_mk,
      LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
    exact E.equiv R u y
  intro Q' hQ'
  apply Representation.equals_on_points sep
  intro u x
  obtain ⟨y,rfl⟩ := i.range.mkQ_surjective x
  rw [(Representation.intertwines_points sep _ _ _).mp hQ'.1,
    (Representation.intertwines_points sep _ _ _).mp hQ]

#print axioms unique_extension
#print axioms quotientBase
#print axioms Factor.quotient_action
end IndB.Borel
