import PhaseTwo.IsotypicSplit

/-! # A rational map of equal-height split modules cannot change the highest label -/

namespace PhaseTwo.LayerSplit
noncomputable section
open CharTwo CharTwo.AffineGroup HeightKernel HeightField Isotypic
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 620000
open GroundFiltration
variable {E B M N L : Type} [Field E] [CharP E 2] [CommRing B] [Algebra E B]
    [AddCommGroup M] [Module E M] [AddCommGroup N] [Module E N] {G : AffineGroup E B}
    [Field L] [Algebra E L] [IsAlgClosed L] {F : (G.extendField L).Flag}
    {d : F.Data} {σ : (splitTorus E F.rank).Hom G.frobeniusTwist}
    {V : G.frobeniusTwist.Representation M} {W : G.frobeniusTwist.Representation N}
    {m : ℤ} {c b : F.P → ℕ} (s : Split d V m c) (t : Split d W m b)

def supported (S : Set F.P) : Submodule E M where
  carrier := {x | ∀ i : ↥s.support, i.val ∉ S → ∀ k, s.e x ⟨i,k⟩ = 0}
  zero_mem' := fun _ _ _ => by rw [map_zero]; rfl
  add_mem' := fun {x y} hx hy i hi k => by rw [map_add,Pi.add_apply,hx _ hi,hy _ hi,add_zero]
  smul_mem' := fun c x hx i hi k => by rw [map_smul,Pi.smul_apply,hx _ hi,smul_zero]

theorem supported_stable (S : Set F.P) : V.CoeffStable (supported s S) := by
  intro u x hx i hi k
  apply Subtype.ext
  rw [← s.act_component,hx _ hi,Submodule.coe_zero,map_zero]

variable [Algebra.FiniteType E B] [CharP L 2] (red : G.Reductive)
    (hs : UpperField.Matches F σ) {T : M →ₗ[E] N} (ht : V.TestMap W T)
include ht

theorem off_diagonal (i : ↥s.support) (l : ↥t.support) (hil : i.val ≠ l.val)
    (k : Fin (c i.val)) (h : Fin (b l.val)) :
    ((splitRows t red hs).read l h).comp (T.comp ((splitRows s red hs).put i k)) = 0 := by
  apply InducedHom.zero red hs d (s.dominant _ i.property) (t.dominant _ l.property)
    (label_test s i) (label_test t l)
    ((s.height _ i.property).trans (t.height _ l.property).symm) hil
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  intro u x
  simp only [LinearMap.comp_apply]
  change ((splitRows t red hs).act l).action u _ =
    (splitRows t red hs).read l h (T ((splitRows s red hs).put i k
      (((splitRows s red hs).act i).action u x)))
  rw [← Rows.read_action,(Bar.FiniteGroup.intertwines_all _ _ _).mp
    ((Representation.intertwines_test _ _ _).mpr ht),Rows.put_action]

include red hs in
theorem map_supported (S : Set F.P) : (supported s S).map T ≤ supported t S := by
  rintro _ ⟨x,hx,rfl⟩ l hl h
  let r := splitRows s red hs
  let u := splitRows t red hs
  change u.read l h (T x) = 0
  rw [← r.total x,map_sum,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i.val ∈ S
  · rw [← r.row_sum,map_sum,map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    exact LinearMap.congr_fun (off_diagonal s t red hs ht i l (fun e => hl (e ▸ hi)) k h) _
  have he : r.row i x = 0 := (r.row_eq_zero i x).mpr (hx i hi)
  rw [he,map_zero,map_zero]
end
end PhaseTwo.LayerSplit
