import ProjBridgeModules

/-! Absolute Frobenius on the given structure sheaf and restriction of
scalars on sheaves of modules. The empty open is included. -/
noncomputable section
namespace ProjBridge.ModSheaf
open TopologicalSpace Char2Atlas
set_option autoImplicit false
set_option maxHeartbeats 450000

variable {K E Y : Type} [Field K] [CharP K 2] [Field E] [Algebra K E] [TopologicalSpace Y]
    {P : GivenSheaf K E Y} {L M : ModSheaf P} {U V : Opens Y}

theorem frobenius_add (e : ℕ) (f g : P.obj U) :
    (f + g) ^ (2 ^ e) = f ^ (2 ^ e) + g ^ (2 ^ e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h2 : (2 : P.obj U) = 0 := by
      have hK : (1 : K) + 1 = 0 := by
        rw [one_add_one_eq_two]
        exact CharP.cast_eq_zero K 2
      have h := congrArg (algebraMap K (P.obj U)) hK
      rw [map_add, map_one, map_zero, one_add_one_eq_two] at h
      exact h
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_sq, h2, zero_mul, zero_mul, add_zero]

def frobeniusMap (P : GivenSheaf K E Y) (e : ℕ) (U : Opens Y) : P.obj U →+* P.obj U where
  toFun f := f ^ (2 ^ e)
  map_one' := one_pow _
  map_zero' := zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))
  map_mul' f g := mul_pow f g _
  map_add' := frobenius_add e

/-- Fᵉ_* L has the same sections and restrictions, with twisted scalars. -/
def push (L : ModSheaf P) (e : ℕ) : ModSheaf P where
  obj := L.obj
  mod U := Module.compHom (L.obj U) (frobeniusMap P e U)
  res := L.res
  id := L.id
  comp := L.comp
  scale i f s := by
    change L.res i (f ^ (2 ^ e) • s) = P.res i f ^ (2 ^ e) • L.res i s
    rw [L.scale, map_pow]
  glue := L.glue

/-- The actual O-linear map O → Fᵉ_* L sending 1 to the chosen section. -/
def along (s : L.obj ⊤) (e : ℕ) : Hom (regular P) (push L e) where
  app U := (LinearMap.id (R := P.obj U) (M := P.obj U)).smulRight
    (show (push L e).obj U from L.res le_top s)
  natural {U V} i f := by
    change P.obj U at f
    change P.res i f ^ (2 ^ e) • L.res le_top s =
      L.res i (f ^ (2 ^ e) • L.res le_top s)
    rw [L.scale, map_pow, L.comp]

theorem along_apply (s : L.obj ⊤) (e : ℕ) (f : P.obj U) :
    (along s e).app U f = (f ^ (2 ^ e)) • L.res le_top s := rfl

def SplitSection (s : L.obj ⊤) : Prop :=
  ∃ (e : ℕ) (_ : 0 < e) (ρ : Hom (push L e) (regular P)),
    ∀ U (f : P.obj U), ρ.app U ((along s e).app U f) = f

def StableAll (P : GivenSheaf K E Y) : Prop :=
  ∀ L : ModSheaf P, Invertible L → ∀ s : L.obj ⊤, s ≠ 0 → SplitSection s

def pushIso (j : Iso L M) (e : ℕ) : Iso (push L e) (push M e) where
  app U := {
    (j.app U).toAddEquiv with
    map_smul' := fun f t => (j.app U).map_smul (f ^ (2 ^ e)) t }
  natural := j.natural

theorem split_pull (j : Iso L M) (s : L.obj ⊤) (h : SplitSection (j.app ⊤ s)) :
    SplitSection s := by
  obtain ⟨e, he, ρ, hρ⟩ := h
  let i := pushIso j e
  let τ : Hom (push L e) (regular P) := {
    app U := (ρ.app U).comp (i.app U).toLinearMap
    natural := by
      intro U V k t
      change ρ.app V (i.app V ((push L e).res k t)) = (regular P).res k (ρ.app U (i.app U t))
      rw [i.natural, ρ.natural] }
  refine ⟨e,he,τ,fun U f => ?_⟩
  change ρ.app U (j.app U (f ^ (2 ^ e) • L.res le_top s)) = f
  rw [map_smul, j.natural]
  exact hρ U f

end ProjBridge.ModSheaf
end
