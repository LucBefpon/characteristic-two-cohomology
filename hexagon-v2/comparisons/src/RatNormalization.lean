import RatYoneda
import RatDeltaProduct

/-!
# Uniqueness and normalization by actual exact sequences

These consequences connect the two independent calculations, by
successive connecting maps and by the graph of multiplication. They also
rule out degree-dependent rescaling of the comparison.
-/

noncomputable section
namespace CharTwo.RatCoh.First
open AffineGroup Bar.Alternate Bar.Resolution Bar.Yoneda
set_option autoImplicit false
attribute [local instance] Rep.action Rep.tower finite_first finite_dist

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] (G : AffineGroup K A) (T : Delta G.firstGroup)
  (d : T.AtZero) (h : T.Universal) {n m : ℕ}

/-- Only the unit and the connecting class of each exact sequence
are used to normalize the graded comparison. -/
def Normalized (f : ∀ i, T.V i (unitRep G.firstGroup) ≃ₗ[K] G.FirstExtq i) : Prop :=
  (f 0 (d.equiv _ ⟨generator G.aug, unit_fixed G.firstGroup _⟩)).val = 1 ∧
    ∀ (i : ℕ) (e : Self G.aug i),
      f (i+1) (Strings.value G.firstGroup d e) =
        G.extensionClass (i+1) (Extension.positive e).project

include h in
theorem sequence_surjective (n : ℕ) :
    Function.Surjective (fun e : Self G.aug n => Strings.value G.firstGroup d e) := by
  intro x
  obtain ⟨v, hv⟩ := (G.extensionClass (n+1)).surjective (external G T d h (n+1) x)
  obtain ⟨e, rfl⟩ := Quotient.exists_rep v
  cases e with
  | positive e =>
    exact ⟨e, (external G T d h (n+1)).injective ((external_sequence G T d h e).trans hv)⟩

include h in
theorem sequence_eq (e f : Self G.aug n) :
    Strings.value G.firstGroup d e = Strings.value G.firstGroup d f ↔ e.Same f :=
  ((external G T d h (n+1)).injective.eq_iff).symm.trans
    ((show external G T d h (n+1) (Strings.value G.firstGroup d e) =
      external G T d h (n+1) (Strings.value G.firstGroup d f) ↔
      G.extensionClass (n+1) (Extension.positive e).project =
      G.extensionClass (n+1) (Extension.positive f).project from
      iff_of_eq (congrArg₂ Eq (external_sequence G T d h e) (external_sequence G T d h f))).trans
        ((G.extensionClass (n+1)).injective.eq_iff.trans Extension.project_eq))

theorem external_normalized : Normalized G T d (external G T d h) :=
  ⟨external_unit G T d h, fun _ => external_sequence G T d h⟩

private theorem agree_on_span {F U V W : Type} [Field F]
    [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (a : U ≃ₗ[F] V) (b c : V ≃ₗ[F] W) (x y : U) (r : F)
    (e : r • x = y) (hb : b (a x) = c (a x)) : b (a y) = c (a y) := by
  rw [← e, map_smul, map_smul, map_smul, hb]

private theorem unit_ext {F B W : Type} [Field F] [CommRing B] [Algebra F B]
    [Module.Finite F B] (L : AffineGroup F B) [AddCommGroup W] [Module F W]
    {D : Delta L} (t : D.AtZero) (b c : D.V 0 (unitRep L) ≃ₗ[F] W)
    (eq : b (t.equiv _ ⟨generator (Dual.augmentation L), unit_fixed _ _⟩) =
      c (t.equiv _ ⟨generator (Dual.augmentation L), unit_fixed _ _⟩)) : b = c := by
  apply LinearEquiv.ext
  intro x
  obtain ⟨v, rfl⟩ := (t.equiv (unitRep L)).surjective x
  let u : fixed (unitRep L) := ⟨generator (Dual.augmentation L), unit_fixed _ _⟩
  have e : val (Dual.augmentation L) v.val • u = v :=
    Subtype.ext (generator_smul (Dual.augmentation L) v.val)
  exact agree_on_span (t.equiv (unitRep L)) b c u v (val (Dual.augmentation L) v.val) e eq

theorem external_unique {f : ∀ i, T.V i (unitRep G.firstGroup) ≃ₗ[K] G.FirstExtq i}
    (hf : Normalized G T d f) : f = external G T d h := by
  funext i
  cases i with
  | zero =>
    exact unit_ext G.firstGroup d (f 0) (external G T d h 0)
      (Subtype.ext (hf.1.trans (external_unit G T d h).symm))
  | succ n =>
    apply LinearEquiv.ext
    refine (sequence_surjective G T d h n).forall.mpr ?_
    intro e
    exact (hf.2 n e).trans (external_sequence G T d h e).symm

include h in
theorem existsUnique_normalized :
    ∃! f : ∀ i, T.V i (unitRep G.firstGroup) ≃ₗ[K] G.FirstExtq i, Normalized G T d f :=
  ⟨external G T d h, external_normalized G T d h, fun _ => external_unique G T d h⟩

include h in
theorem sequence_baer (e f : Self G.aug n) :
    Strings.value G.firstGroup d (e.baer f) =
      Strings.value G.firstGroup d e + Strings.value G.firstGroup d f := by
  apply (external G T d h (n+1)).injective
  exact (external_sequence G T d h (e.baer f)).trans
    ((show G.extensionClass (n+1) (Extension.positive (e.baer f)).project =
      G.extensionClass (n+1) (Extension.positive e).project +
      G.extensionClass (n+1) (Extension.positive f).project from
        Subtype.ext (G.extensionClass_baer e f)).trans
          ((congrArg₂ (· + ·) (external_sequence G T d h e).symm (external_sequence G T d h f).symm).trans
            (map_add (external G T d h (n+1)) _ _).symm))

theorem sequence_splice (e : Self G.aug n) (f : Self G.aug m) :
    d.product h (Strings.value G.firstGroup d e) (Strings.value G.firstGroup d f) =
      Delta.AtZero.renumber T (show m+n+1+1 = n+1+(m+1) by omega)
        (Strings.value G.firstGroup d (e.splice f)) := by
  apply (external G T d h (n+1+(m+1))).injective
  apply Subtype.ext
  exact (external_product G T d h _ _).trans
    ((congrArg₂ (· * ·) (congrArg Subtype.val (external_sequence G T d h e))
      (congrArg Subtype.val (external_sequence G T d h f))).trans
      ((G.extensionClass_splice e f).symm.trans
        ((external_renumber G T d h (show m+n+1+1 = n+1+(m+1) by omega)
          (Strings.value G.firstGroup d (e.splice f))).trans
            (congrArg Subtype.val (external_sequence G T d h (e.splice f)))).symm))

end CharTwo.RatCoh.First

#print axioms CharTwo.RatCoh.First.sequence_surjective
#print axioms CharTwo.RatCoh.First.sequence_eq
#print axioms CharTwo.RatCoh.First.existsUnique_normalized
#print axioms CharTwo.RatCoh.First.sequence_baer
#print axioms CharTwo.RatCoh.First.sequence_splice
