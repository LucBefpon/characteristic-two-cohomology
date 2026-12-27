import PhaseTwo.ManuscriptEarlyBarAlgebra
import CharTwo.Restricted

/-! # Restricted PBW in the augmentation ideal -/

namespace PhaseTwo.Manuscript.Bar
noncomputable section
open CharTwo CharTwo.G2SL4
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K W : Type} [Field K] [CharP K 2] [AddCommGroup W] [Module K W]
  {n : ℕ} (P : RestrictedLie K W) (e : Module.Basis (Fin n) K W)

open CharTwo.Bar
abbrev I := augmentationIdeal (aug P e)

def incl : W →ₗ[K] I P e where
  toFun x := ⟨gen P e x,aug_gen P e x⟩
  map_add' x y := Subtype.ext (map_add (gen P e) x y)
  map_smul' c x := Subtype.ext (map_smul (gen P e) c x)

theorem incl_square (x : W) : incl P e x * incl P e x = incl P e (P.rsq x) :=
  Subtype.ext (gen_square P e x)

def restricted : CharTwo.Restricted K W (I P e) (Fin n) where
  basis := e
  incl := incl P e
  inj := fun _ _ h => gen_injective P e (congrArg Subtype.val h)
  square x := ⟨P.rsq x,(incl_square P e x).symm⟩

def embed : I P e →ₗ[K] U P e := (I P e).toSubmodule.subtype

theorem embed_word (a : Block (Fin n)) :
    embed P e (word (restricted P e).v a) = uWord P e (some a) := by
  rw [uWord,ordered_prod]
  exact word_augmentationIdeal _ _

theorem word_independent : LinearIndependent K (word (restricted P e).v) := by
  apply LinearIndependent.of_comp (embed P e)
  rw [show embed P e ∘ word (restricted P e).v = uWord P e ∘ some from funext (embed_word P e)]
  exact (uWord_independent P e).comp some (by intro a b h; exact Option.some.inj h)

theorem word_span : ⊤ ≤ Submodule.span K (Set.range (word (restricted P e).v)) := by
  let p : U P e →ₗ[K] U P e := LinearMap.id - (aug P e).toLinearMap.smulRight 1
  have hp (u : U P e) : p u = u - aug P e u • (1 : U P e) := rfl
  let S := Submodule.span K (Set.range (word (restricted P e).v))
  have h : Submodule.span K (Set.range (uWord P e)) ≤ (S.map (embed P e)).comap p := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,rfl⟩
    change p (uWord P e a) ∈ S.map (embed P e)
    cases a with
    | none =>
      rw [hp,show uWord P e none = 1 from rfl,map_one,one_smul,sub_self]
      exact Submodule.zero_mem _
    | some b =>
      rw [hp,← embed_word,show aug P e (embed P e (word (restricted P e).v b)) = 0 from
        (word (restricted P e).v b).property,zero_smul,sub_zero]
      exact ⟨_,Submodule.subset_span ⟨b,rfl⟩,rfl⟩
  intro u _
  have hu : p u.val ∈ S.map (embed P e) := h (uWord_span P e (Submodule.mem_top (x := u.val)))
  rw [hp,show aug P e u.val = 0 from u.property,zero_smul,sub_zero] at hu
  obtain ⟨v,hv,hvu⟩ := hu
  exact (show v = u from Subtype.ext hvu) ▸ hv

def presentation : PBW.Presentation K (restricted P e).v where
  square := (restricted P e).square_span
  bracket := (restricted P e).bracket_span
  basis := Module.Basis.mk (word_independent P e) (word_span P e)
  on_basis _ := Module.Basis.mk_apply _ _ _

end
end PhaseTwo.Manuscript.Bar
