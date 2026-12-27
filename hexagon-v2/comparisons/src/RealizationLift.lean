import RealizationPure
import RealizationReflector

/-! # Lifting source reflections to the generated matrix group -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction.Operators
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice Module.End
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {L M : Type} [Field L] [CharZero L] [AddCommGroup M] [Module L M] (S : Operators d L M)
  {a : F.P} {x : M}

def group : Subgroup (Module.End L M)ˣ :=
  Subgroup.closure {u | u ∈ S.torus.range ∨
    (∃ i t, u = flow (S.nil_rise i) t) ∨ (∃ i t, u = flow (S.nil_fall i) t)}

theorem torus_mem (t : TorusPoints L F.rank) : S.torus t ∈ S.group :=
  Subgroup.subset_closure (.inl ⟨t,rfl⟩)

theorem rise_mem (i : Node d) (t : L) : flow (S.nil_rise i) t ∈ S.group :=
  Subgroup.subset_closure (.inr (.inl ⟨i,t,rfl⟩))

theorem fall_mem (i : Node d) (t : L) : flow (S.nil_fall i) t ∈ S.group :=
  Subgroup.subset_closure (.inr (.inr ⟨i,t,rfl⟩))

theorem rep_mem (i : Node d) : S.rep i ∈ S.group :=
  S.group.mul_mem (S.group.mul_mem (S.rise_mem i 1) (S.fall_mem i (-1))) (S.rise_mem i 1)

variable [Module.Finite L M]

theorem rep_pure (i : Node d) (hx : PureWeight S.D a x) :
    PureWeight S.D (d.rootReflection i.val a) ((S.rep i).val x) := by
  apply S.pure_of_H
  intro y
  let c := (Lattice.pair i.val y : L)
  have he : conj (S.rep i) (S.H y - c • S.H (d.coroot i.val)) = S.H y := by
    rw [map_sub,map_smul,S.rep_toral,S.rep_toral,(d.reflection _ (nodeRoot i)).1,Int.cast_ofNat]
    unfold c
    module
  have hh := mul_conj (S.rep i) (S.H y - c • S.H (d.coroot i.val))
  rw [he] at hh
  rw [← mul_apply_eq_comp,hh,mul_apply_eq_comp,LinearMap.sub_apply,LinearMap.smul_apply,
    S.H_apply _ hx,S.H_apply _ hx,map_sub,map_smul,map_smul,map_smul,d.reflection_apply,
    sub_pair,smul_pair,Int.cast_sub,Int.cast_mul]
  unfold c
  module

def implemented : Submonoid (Module.End ℤ F.P) where
  carrier := {w | ∃ u ∈ S.group, ∀ a x, PureWeight S.D a x → PureWeight S.D (w a) (u.val x)}
  one_mem' := ⟨1,S.group.one_mem,fun _ _ h => h⟩
  mul_mem' := by
    rintro f g ⟨u,hu,he⟩ ⟨v,hv,hf⟩
    exact ⟨u*v,S.group.mul_mem hu hv,fun a x h => he _ _ (hf a x h)⟩

theorem simple_implemented (i : Node d) : d.rootReflection i.val ∈ S.implemented :=
  ⟨S.rep i,S.rep_mem i,fun _ _ => S.rep_pure i⟩

omit [Module.Finite L M] in
theorem witness {w : Module.End ℤ F.P} (hw : w ∈ S.implemented) :
    ∃ u ∈ S.group, ∀ t t' : TorusPoints L F.rank, (∀ a, character (w a) t = character a t') →
      u⁻¹ * S.torus t * u = S.torus t' := by
  obtain ⟨u,hu,he⟩ := hw
  refine ⟨u,hu,fun t t' h => ?_⟩
  rw [mul_assoc,inv_mul_eq_iff_eq_mul]
  apply Units.ext
  rw [Units.val_mul,Units.val_mul]
  apply S.eq_of_pure
  intro a x hx
  rw [mul_apply_eq_comp,S.torus_apply _ (he a x hx),mul_apply_eq_comp,S.torus_apply _ hx,
    map_smul,h]

variable [Infinite K]

theorem reflection_witness (hs : d.RootSupport) (hd : d.NoDouble) (ha : a ∈ d.roots) :
    ∃ u ∈ S.group, ∀ t : TorusPoints L F.rank,
      u⁻¹ * S.torus t * u = S.torus (t * (cocharacter (d.coroot a) (character a t))⁻¹) := by
  obtain ⟨u,hu,he⟩ := S.witness (reflections_mem hs hd S.implemented S.simple_implemented ha)
  refine ⟨u,hu,fun t => he t _ (fun b => ?_)⟩
  rw [d.reflection_apply,sub_eq_add_neg,character_add,character_neg,character_mul,
    character_inv,character_pair,character_smul]

#print axioms rep_pure
#print axioms reflection_witness
end PhaseTwo.Manuscript.Forms.Construction.Operators
