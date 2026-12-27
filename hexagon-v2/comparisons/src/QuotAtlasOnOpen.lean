import QuotAtlasFunctions
import Char2AtlasUniform

/-! Global sections of the open as a space in its own right. -/
namespace QuotAtlas
open TopologicalSpace Char2Atlas CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
open PhaseTwo.ManuscriptEmbedding (Extension translate_base)
noncomputable section
set_option autoImplicit false

variable {K A R E Y : Type} [Field K] [Field E] [Algebra K E] [TopologicalSpace Y]
    [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {G : AffineGroup K A} {X : G.AlgebraAction R} {F : G.Flag} {d : F.Data}
    {U : Set R} {C : R →+ R} {D : E →+ E}

def sameSections (L : Y → Subalgebra K E) {W V : Opens Y} (i : V ≤ W) (j : W ≤ V) :
    Sec L W ≃ₐ[K] Sec L V where
  toFun := restrict i
  invFun := restrict j
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def onWhole (L : Y → Subalgebra K E) (W : Opens Y) :
    Sec L W ≃ₐ[K] Sec (fun x : W => L x.val) ⊤ :=
  let o := openId L W
  let i : o.image (show (⊤ : Opens W) ≤ ⊤ from le_rfl) ≤ W := by
    rintro _ ⟨x,_,rfl⟩
    exact x.val.property
  let j : W ≤ o.image (show (⊤ : Opens W) ≤ ⊤ from le_rfl) :=
    fun x hx => ⟨⟨⟨x,hx⟩,trivial⟩,trivial,rfl⟩
  (sameSections L i j).trans (o.pull le_rfl)

theorem onWhole_value (L : Y → Subalgebra K E) (W : Opens Y) (s : Sec L W)
    (x : (⊤ : Opens W)) : (onWhole L W s).val x = s.val x.val := rfl

abbrev openRings (K E : Type) [Field K] [Algebra K R] [Field E] [Algebra K E]
    [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E] (U : Set R) :=
  fun x : zariski U => Base.rings K R E x.val

def onQuotient (E : Type) [Field E] [Algebra K E] [Algebra R E]
    [IsScalarTower K R E] [IsFractionRing R E] (U : Set R) :
    global (represented K U) ≃ₐ[K] Sec (openRings K E U) ⊤ :=
  (Sections.comparison E U).trans (onWhole _ _)

theorem quotient_value (a : R) (x : (⊤ : Opens (zariski U))) :
    (onQuotient E U (restrictGlobal K U a)).val x = algebraMap R E a := rfl

theorem quotient_pull (hs : (Base.action X E).Invariant ⊤ (zariski U : Set (PrimeSpectrum R)))
    (g : G.Point K) (a : R) :
    ((Base.action X E).onOpen hs).pullTo g (U := ⊤) (V := ⊤) (fun _ _ => trivial)
      (onQuotient E U (restrictGlobal K U a)) =
      onQuotient E U (restrictGlobal K U (X.act g a)) :=
  sec_ext fun _ => translate_base (X := X) (E := E) g a

theorem quotient_split {τ : Operator (Base.rings K R E) 1}
    (h : Extension C D)
    (hv : ∀ V (s : Sec (Base.rings K R E) V) (x : V), (τ.app V s).val x = D (s.val x))
    (a : R) :
    ((openId (Base.rings K R E) (zariski U)).transport τ).app ⊤
      (onQuotient E U (restrictGlobal K U a)) =
      onQuotient E U (restrictGlobal K U (C a)) := by
  apply sec_ext
  intro x
  rw [Identification.transport_values _ hv]
  exact h.base a

#print axioms onQuotient
#print axioms quotient_pull
#print axioms quotient_split

end
end QuotAtlas
