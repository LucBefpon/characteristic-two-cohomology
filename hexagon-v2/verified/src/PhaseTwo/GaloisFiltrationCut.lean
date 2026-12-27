import PhaseTwo.GaloisFiltrationData

/-! # Inverse images of finite sets of orbit pieces under the symbol map -/

noncomputable section
namespace PhaseTwo.GaloisFiltration
open CharTwo CharTwo.AffineGroup CohomologyHeight HeightKernel
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 580000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    {H : AffineGroup K A} {U : Increasing K R} {X : H.AlgebraAction R}
    {Y : H.AlgebraAction U.Gr} {D : ℕ → Submodule K R}
    {E I : Type} [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
variable (b : Basis U X Y D) (r : Columns U Y D E I)

def level (U : Increasing K R) (D : ℕ → Submodule K R) (q : ℕ) (m : ℤ) :=
  D q ⊓ U.space m

variable (q : ℕ) (m : ℤ)

include b in
theorem Basis.level_finite : Module.Finite K (level U D q m) := by
  let := b.finite q
  exact Module.Finite.of_injective (Submodule.inclusion (show level U D q m ≤ D q from inf_le_left))
    (Submodule.inclusion_injective _)

include b in
theorem Basis.level_stable : X.rep.CoeffStable (level U D q m) := by
  rintro u x ⟨hx,h⟩
  exact ⟨b.stable q u x hx,(b.induced m ⟨x,h⟩ u).choose⟩

/-- Keep all lower heights in this degree and only the indicated orbits in the current symbol. -/
def Columns.cut (S : Finset r.s.Index) : Submodule K R where
  carrier := {x | x ∈ D q ∧ ∃ hx : x ∈ U.space m,
    ∀ a ∉ S, r.s.projection a (U.term m ⟨x,hx⟩) = 0}
  zero_mem' := ⟨(D q).zero_mem,(U.space m).zero_mem,fun a _ => by
    change r.s.projection a (U.term m 0) = 0
    rw [map_zero,map_zero]⟩
  add_mem' := by
    rintro x y ⟨hx,hx',ha⟩ ⟨hy,hy',hb⟩
    refine ⟨(D q).add_mem hx hy,(U.space m).add_mem hx' hy',fun a h => ?_⟩
    change r.s.projection a (U.term m (⟨x,hx'⟩ + ⟨y,hy'⟩)) = 0
    rw [map_add,map_add,ha a h,hb a h,add_zero]
  smul_mem' := by
    rintro c x ⟨hx,hx',ha⟩
    refine ⟨(D q).smul_mem c hx,(U.space m).smul_mem c hx',fun a h => ?_⟩
    change r.s.projection a (U.term m (c • (⟨x,hx'⟩ : U.space m))) = 0
    rw [map_smul,map_smul,ha a h,smul_zero]

theorem Columns.cut_le (S : Finset r.s.Index) :
    r.cut q m S ≤ level U D q m := by
  rintro x ⟨hx,hm,_⟩
  exact ⟨hx,hm⟩

theorem Columns.cut_mono {S T : Finset r.s.Index} (hst : S ⊆ T) :
    r.cut q m S ≤ r.cut q m T := by
  rintro x ⟨hx,hm,ha⟩
  exact ⟨hx,hm,fun a h => ha a (fun he => h (hst he))⟩

theorem Columns.cut_empty : r.cut q m ∅ = level U D q (m-1) := by
  apply le_antisymm
  · rintro x ⟨hx,hm,ha⟩
    refine ⟨hx,(U.term_zero_iff ⟨x,hm⟩).mp ?_⟩
    exact r.s.projection_separate fun a => (ha a (Finset.notMem_empty _)).trans (map_zero _).symm
  rintro x ⟨hx,hm⟩
  have he := U.mono (show m-1 ≤ m by omega) hm
  refine ⟨hx,he,fun a _ => ?_⟩
  rw [(U.term_zero_iff ⟨x,he⟩).mpr hm,map_zero]

theorem Columns.level_le (S : Finset r.s.Index) :
    level U D q (m-1) ≤ r.cut q m S := by
  rw [← r.cut_empty q m]
  exact r.cut_mono q m (Finset.empty_subset _)

include b in
theorem Columns.cut_stable (S : Finset r.s.Index) :
    X.rep.CoeffStable (r.cut q m S) := by
  rintro u x ⟨hx,hm,ha⟩
  obtain ⟨hy,he⟩ := b.induced m ⟨x,hm⟩ u
  refine ⟨b.stable q u x hx,hy,fun a h => ?_⟩
  rw [← he,r.read,ha a h,map_zero]

end PhaseTwo.GaloisFiltration
