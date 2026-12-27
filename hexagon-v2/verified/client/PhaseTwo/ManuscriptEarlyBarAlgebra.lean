import PhaseTwo.ManuscriptEarlyBarRegular
import PhaseTwo.ManuscriptEarlyBarMonomial

/-! # An augmented algebra with ordered basis -/

namespace PhaseTwo.Manuscript.Bar
noncomputable section
open CharTwo CharTwo.G2SL4
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K W : Type} [Field K] [CharP K 2] [AddCommGroup W] [Module K W]
  {n : ℕ} (P : RestrictedLie K W) (e : Module.Basis (Fin n) K W)

open CharTwo.Bar

def lift : W →ₗ[K] Ops K n × K := (left P e).prod 0

theorem lift_square (x : W) : lift P e x * lift P e x = lift P e (P.rsq x) :=
  Prod.ext (left_square P e x) (zero_mul _)

theorem lift_rel : PBW.Relations K (fun i => lift P e (e i)) := by
  have h := relations (R := Ops K n × K) P e (lift P e) (lift_square P e)
  exact h

/-- This algebra realizes the universal mapping property of the restricted
enveloping algebra. The second coordinate records its augmentation. -/
def U : Subalgebra K (Ops K n × K) :=
  algebra (fun i => lift P e (e i)) (lift_rel P e)

instance uRing : Ring ↥(U P e) := Subalgebra.toRing (R := K) (A := Ops K n × K) (U P e)

theorem lift_mem (x : W) : lift P e x ∈ U P e := by
  have h := points_mem (R := Ops K n × K) e (lift P e) x
  exact h

def gen : W →ₗ[K] U P e where
  toFun x := ⟨lift P e x,lift_mem P e x⟩
  map_add' x y := Subtype.ext (map_add (lift P e) x y)
  map_smul' c x := Subtype.ext (map_smul (lift P e) c x)

theorem gen_injective : Function.Injective (gen P e) := fun _ _ h =>
  left_injective P e (congrArg (fun u : U P e => u.val.1) h)

theorem gen_square (x : W) : gen P e x * gen P e x = gen P e (P.rsq x) :=
  Subtype.ext (lift_square P e x)

def aug : U P e →ₐ[K] K := (AlgHom.snd K (Ops K n) K).comp (U P e).val

theorem aug_gen (x : W) : aug P e (gen P e x) = 0 := rfl

def uWord : Index n → U P e := ordered (R := U P e) (fun i => gen P e (e i))

def vacuum : U P e →ₗ[K] Words K n where
  toFun u := u.val.1 (atom K [])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem vacuum_prod (l : List (Fin n)) (hl : l.Pairwise (· < ·)) :
    vacuum P e (l.map (fun i => gen P e (e i))).prod = atom K l := by
  induction l with
  | nil => rfl
  | cons i t ih =>
    rw [List.map_cons,List.prod_cons]
    change left P e (e i) (vacuum P e _) = _
    rw [ih (List.pairwise_cons.mp hl).2,prepend _ _ _ _ hl]

theorem vacuum_word (a : Index n) : vacuum P e (uWord P e a) = atom K (letters a) := by
  rw [uWord,ordered_prod,vacuum_prod _ _ _ (letters_sorted a)]

theorem uWord_independent : LinearIndependent K (uWord P e) := by
  apply LinearIndependent.of_comp (vacuum P e)
  rw [show vacuum P e ∘ uWord P e = atom K ∘ letters from funext (vacuum_word P e)]
  exact (Finsupp.linearIndependent_single_one (ι := List (Fin n)) (R := K)).comp letters letters_inj

theorem uWord_span : ⊤ ≤ Submodule.span K (Set.range (uWord P e)) := by
  intro u _
  have h : u.val ∈ orderedSpan K (fun i => lift P e (e i)) := u.property
  have H : u.val ∈ (Submodule.span K (Set.range (uWord P e))).map
      (U P e).val.toLinearMap := by
    rw [Submodule.map_span,← Set.range_comp]
    have he : (U P e).val.toLinearMap ∘ uWord P e =
        ordered (fun i => lift P e (e i)) := funext fun a =>
      ordered_map (K := K) (R := U P e) (S := Ops K n × K) (fun i => gen P e (e i)) (U P e).val a
    rw [he]
    exact h
  obtain ⟨v,hv,hvu⟩ := H
  exact (show v = u from Subtype.ext hvu) ▸ hv

def basis : Module.Basis (Index n) K (U P e) :=
  Module.Basis.mk (uWord_independent P e) (uWord_span P e)

theorem basis_apply (a : Index n) : basis P e a = uWord P e a := Module.Basis.mk_apply _ _ _

end
end PhaseTwo.Manuscript.Bar
