import CharTwo.BarYoneda

/-!
# Finite terms in the normalized injective resolution

A homogeneous cochain embeds into the space of linear maps from the
augmentation ideal to the preceding homogeneous cochains. Coinduction
therefore gives finite-dimensional injectives in each degree. The total
resolution may still be infinite dimensional.
-/

namespace CharTwo.Bar.Yoneda
open Resolution
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Ring A] [Algebra K A]
    {ε : A →ₐ[K] K} {X Y X' Y' Z : Obj A} {p q n : ℕ}

namespace Obj

/-- For an algebra finite over a field, finite generation and finite
dimension over that field give the same full subcategory. -/
abbrev Finite (X : Obj A) : Prop := Module.Finite A X.V

theorem finite_iff [Module.Finite K A] (X : Obj A) [Module K X.V] [IsScalarTower K A X.V] :
    X.Finite ↔ Module.Finite K X.V :=
  ⟨fun _ => Module.Finite.trans A X.V,fun _ => Module.Finite.of_restrictScalars_finite K A X.V⟩

theorem finite_pair (x : X.Finite) (y : Y.Finite) : (X.pair Y).Finite := by
  change Module.Finite A (X.V × Y.V)
  refine Module.Finite.of_exact (f := LinearMap.inl A X.V Y.V) (g := LinearMap.snd A X.V Y.V)
    (fun z => ?_) (fun b => ⟨(0,b),rfl⟩)
  exact ⟨fun h => ⟨z.1,Prod.ext rfl h.symm⟩,fun ⟨a,ha⟩ => by rw [← ha]; rfl⟩

end Obj

theorem unit_finite (ε : A →ₐ[K] K) : (unitObj ε).Finite := by
  let _ : Module.Finite K (Ground ε) := inferInstanceAs (Module.Finite K K)
  exact Module.Finite.of_restrictScalars_finite K A (Ground ε)

theorem Short.finite_of_ends (s : Short X Y) (hx : X.Finite) (hy : Y.Finite) : s.M.Finite :=
  Module.Finite.of_exact (LinearMap.exact_iff.mpr s.exact.symm) s.surj

theorem Short.finite_right (s : Short X Y) (hm : s.M.Finite) : Y.Finite :=
  Module.Finite.of_surjective s.p s.surj

theorem Short.finite_left [IsNoetherianRing A] (s : Short X Y) (hm : s.M.Finite) : X.Finite :=
  Module.Finite.of_injective s.i s.inj

theorem Short.finite_iff [IsNoetherianRing A] (s : Short X Y) :
    s.M.Finite ↔ X.Finite ∧ Y.Finite :=
  ⟨fun h => ⟨s.finite_left h,s.finite_right h⟩,fun h => s.finite_of_ends h.1 h.2⟩

/-- Every middle module in the displayed exact sequence is finite. -/
def Seq.FiniteTerms : {X Y : Obj A} → {n : ℕ} → Seq X Y n → Prop
  | _,_,_,.one s => s.M.Finite
  | _,_,_,.cons s t => s.M.Finite ∧ t.FiniteTerms

theorem Seq.FiniteTerms.ends [IsNoetherianRing A] {t : Seq X Y n} (h : t.FiniteTerms) :
    X.Finite ∧ Y.Finite := by
  induction t with
  | one s => exact s.finite_iff.mp h
  | cons s t ih => exact ⟨s.finite_left h.1,(ih h.2).2⟩

def Extension.FiniteTerms : {n : ℕ} → Extension ε n → Prop
  | _,.zero _ => True
  | _,.positive e => e.FiniteTerms

namespace FiniteTerms
open Cochain
variable (K) (U : Type) [NonUnitalRing U] [Module K U]

theorem piece_finite [Module.Finite K U] (q : ℕ) : Module.Finite K (piece K U q) := by
  induction q with
  | zero =>
    let f : piece K U 0 →ₗ[K] K := {
      toFun x := x.val []
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    refine Module.Finite.of_injective f (fun x y h => Subtype.ext ?_)
    exact (of_mem_piece_zero x.property).trans
      ((congrArg (algebraMap K (Cochain K U)) h).trans (of_mem_piece_zero y.property).symm)
  | succ q ih =>
    let f : piece K U (q+1) →ₗ[K] (U →ₗ[K] piece K U q) := {
      toFun x := {
        toFun u := ⟨shift u x.val,shift_mem x.property u⟩
        map_add' u v := Subtype.ext (shift_add u v x.val)
        map_smul' c u := Subtype.ext (shift_smul c u x.val) }
      map_add' _ _ := LinearMap.ext fun _ => Subtype.ext (Cochain.ext fun _ => rfl)
      map_smul' _ _ := LinearMap.ext fun _ => Subtype.ext (Cochain.ext fun _ => rfl) }
    refine Module.Finite.of_injective f (fun x y h => Subtype.ext (Cochain.ext ?_))
    intro l
    cases l with
    | nil =>
      exact (mem_piece.mp x.property [] (by simp)).trans (mem_piece.mp y.property [] (by simp)).symm
    | cons u l => exact congrArg (fun v : ↥(piece K U q) => v.val l) (LinearMap.congr_fun h u)

variable {K} [Module.Finite K A] (ε : A →ₐ[K] K)

theorem augmentation_finite : Module.Finite K (V ε) := by
  let j : V ε →ₗ[K] A := {
    toFun x := x.val
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  exact Module.Finite.of_injective j Subtype.val_injective

theorem term_finite (n : ℕ) : Module.Finite K (term ε n) := by
  let _ := augmentation_finite ε
  let _ := piece_finite K (V ε) n
  let f : term ε n →ₗ[K] (A →ₗ[K] piece K (V ε) n) := {
    toFun x := x.val.lin.codRestrict _ ((mem_term ε).mp x.property)
    map_add' _ _ := LinearMap.ext fun _ => Subtype.ext rfl
    map_smul' _ _ := LinearMap.ext fun _ => Subtype.ext rfl }
  exact Module.Finite.of_injective f (fun _ _ h => Subtype.ext (Coind.ext fun a =>
    congrArg Subtype.val (LinearMap.congr_fun h a)))

theorem term_injective (n : ℕ) :
    Module.Finite K (term ε n) ∧ IsInjectiveModule A (term ε n) :=
  ⟨term_finite ε n,Resolution.term_injective ε n⟩

include K in
theorem noetherian : IsNoetherianRing A :=
  isNoetherianRing_iff.mpr (isNoetherian_of_tower K (inferInstance : IsNoetherian K A))

end FiniteTerms

theorem Identifies.finite [Module.Finite K A] {u : ToI ε X} (h : Identifies ε p u) : X.Finite := by
  let _ := FiniteTerms.term_finite ε p
  let _ : IsNoetherian A (term ε p) :=
    isNoetherian_of_tower K (inferInstance : IsNoetherian K (term ε p))
  exact Module.Finite.of_injective (u.codRestrict _ h.atTerm) (fun _ _ he => h.inj (congrArg Subtype.val he))

end
end CharTwo.Bar.Yoneda
