import PhaseTwo.ABDegreeTransfer

/-! # Finite exact sequences in the subrepresentations -/

namespace PhaseTwo.ABDegree
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.AffineGroup.Flag
open CharTwo.ExtensionA204.OrbitAndOrdinary
open LeviCheck
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A M : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {L : AffineGroup K A} {F : L.Flag}
    {d : F.Data} {V : L.Representation M}
    {P Q S T U : Submodule K M} {μ : F.P}


open scoped TensorProduct
variable {N : Type} [AddCommGroup N] [Module K N] {W : L.Representation N}
    {D : Submodule K N}

/-- The actual linear map between the two subspaces is a rational
surjection. Source, target and kernel have finite good filtrations.
The stated last kernel stage computes the kernel over every test algebra. -/
def FiniteRestriction (d : F.Data) (sep : L.separating)
    (V : L.Representation M) (W : L.Representation N)
    {S : Submodule K M} {D : Submodule K N} (f : S →ₗ[K] D) : Prop :=
  Function.Surjective f ∧
  ∃ (X : L.Representation S) (Y : L.Representation D),
    Representation.TestMap X V S.subtype ∧ Representation.TestMap Y W D.subtype ∧
    Representation.TestMap X Y f ∧ FiniteGood d X ⊤ sep ∧ FiniteGood d Y ⊤ sep ∧
    ∃ J : GoodFiltrationSub d X (LinearMap.ker f), RationalSub J sep ∧
      StrictStages (LinearMap.ker f) J.stage ∧ ∃ n, J.stage n = LinearMap.ker f ∧
      ∀ (R : Type) [CommRing R] [Algebra K R], Function.Surjective (f.baseChange R) ∧
        SubStages.over J R n = LinearMap.ker (f.baseChange R)

omit [IsAlgClosed K] in
theorem onto_scalar {f : M →ₗ[K] N} (h : Function.Surjective f)
    (R : Type) [CommRing R] [Algebra K R] : Function.Surjective (f.baseChange R) := by
  obtain ⟨p,hp⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  intro x
  refine ⟨p.baseChange R x,?_⟩
  rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp,hp,LinearMap.baseChange_id]
  rfl

omit [IsAlgClosed K] in
theorem induced_restriction (sep : L.separating) (hs : Weights.Stable V.onPoints S)
    (hd : Weights.Stable W.onPoints D) {p : M →ₗ[K] N} {f : S →ₗ[K] D}
    (hp : Representation.TestMap V W p) (he : ∀ x : S, (f x).val = p x.val) :
    Representation.TestMap (induced sep V S hs) (induced sep W D hd) f := by
  apply (Representation.intertwines_test _ _ _).mp
  apply (Representation.intertwines_points sep _ _ _).mpr
  intro g x
  apply D.subtype_injective
  rw [induced_points sep hd]
  change W.onPoints g (f x).val = (f _).val
  rw [he,he,← Submodule.subtype_apply,← Submodule.subtype_apply,induced_points sep hs]
  exact (Representation.intertwines_points sep _ _ _).mp
    ((Representation.intertwines_test _ _ _).mpr hp) _ _

theorem series_kernel {p : M →ₗ[K] N} {f : S →ₗ[K] D}
    (hk : Series d V ⊥ (S ⊓ LinearMap.ker p))
    (sep : L.separating) (hs : Weights.Stable V.onPoints S)
    (he : ∀ x : S, (f x).val = p x.val) :
    Series d (induced sep V S hs) ⊥ (LinearMap.ker f) := by
  have hr : S ⊓ LinearMap.ker p ≤ LinearMap.range S.subtype :=
    le_trans inf_le_left (Submodule.range_subtype S).ge
  have k : (S ⊓ LinearMap.ker p).comap S.subtype = LinearMap.ker f := by
    apply Submodule.ext
    intro x
    change (x.val ∈ S ∧ p x.val = 0) ↔ f x = 0
    rw [← he]
    exact ⟨fun h => Subtype.ext h.2,fun h => ⟨x.property,congrArg Subtype.val h⟩⟩
  rw [← k]
  exact hk.preimage _ S.subtype_injective (induced_points sep hs) hr

theorem exact_of_series [CharP K 2] [Algebra.FiniteType K A]
    (red : L.Reductive) {p : M →ₗ[K] N} {f : S →ₗ[K] D}
    (hs : Series d V ⊥ S) (hd : Series d W ⊥ D)
    (hk : Series d V ⊥ (S ⊓ LinearMap.ker p)) (hp : Representation.TestMap V W p)
    (he : ∀ x : S, (f x).val = p x.val) (ho : Function.Surjective f) :
    FiniteRestriction d (L.separating_of_smooth red.smooth) V W f := by
  let sep := L.separating_of_smooth red.smooth
  obtain ⟨J,hJ,hI,n,hn⟩ := (series_kernel hk sep hs.stable he).finiteGood red
  refine ⟨ho,induced sep V S hs.stable,induced sep W D hd.stable,
    (Representation.intertwines_test _ _ _).mp (induced_subtype sep hs.stable),
    (Representation.intertwines_test _ _ _).mp (induced_subtype sep hd.stable),
    induced_restriction sep hs.stable hd.stable hp he,
    (hs.subtype sep hs.stable).finiteGood red,(hd.subtype sep hd.stable).finiteGood red,
    J,hJ,hI,n,hn,fun R _ _ => ⟨onto_scalar ho R,?_⟩⟩
  have ex : Function.Exact (LinearMap.ker f).subtype f :=
    LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm
  unfold SubStages.over
  rw [hn]
  exact (LinearMap.exact_iff.mp (Representation.exact_test R ex ho)).symm


end
end PhaseTwo.ABDegree
