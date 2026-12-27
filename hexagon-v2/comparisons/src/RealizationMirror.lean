import RealizationStable
import Mathlib.Algebra.CharZero.Infinite

/-! # Actual conjugators on the matrix weight spaces -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction.Operators
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice Module.End
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data}
  {L M : Type} [Field L] [AddCommGroup M] [Module L M]
  {a b : F.P} {X : Module.End L M} (S : Operators d L M)

theorem conj_injective (u : (Module.End L M)ˣ) : Function.Injective (conj u) := by
  intro X Y h
  have e := congrArg (conj u⁻¹) h
  rwa [← conj_mul,← conj_mul,inv_mul_cancel,conj_one,conj_one] at e

theorem conj_ne {X : Module.End L M} (u : (Module.End L M)ˣ) (h : X ≠ 0) : conj u X ≠ 0 :=
  fun he => h (conj_injective u (he.trans (map_zero _).symm))

theorem conj_br (u : (Module.End L M)ˣ) (X Y : Module.End L M) :
    conj u (br X Y) = br (conj u X) (conj u Y) := by
  have he (A B : Module.End L M) : conj u (A*B) = conj u A * conj u B := by
    rw [conj_apply u B,← mul_assoc,← mul_assoc,mul_conj,mul_assoc u.val A B,conj_apply]
  rw [br_eq,br_eq,map_sub,he,he]

variable [Module.Finite L M] [CharZero L]

theorem conjugator {w : Module.End ℤ F.P} (hw : w ∈ S.implemented) :
    ∃ u ∈ S.group, ∀ a X, S.Shift a X → S.Shift (w a) (conj u X) := by
  obtain ⟨u,hu,he⟩ := S.witness hw
  refine ⟨u,hu,fun a X h => S.shift_of_character (fun t => ?_)⟩
  have hh : S.torus t * u = u * S.torus (pullPoints L w t) := by
    have hr := he t (pullPoints L w t) (fun c => (character_pull _ _ _).symm)
    rw [mul_assoc,inv_mul_eq_iff_eq_mul] at hr
    exact hr
  rw [← conj_mul,hh,conj_mul,h.character,map_smul,character_pull]

theorem mirror (i : Node d) :
    ∃ u ∈ S.group, ∀ a X, S.Shift a X → S.Shift (d.rootReflection i.val a) (conj u X) :=
  S.conjugator (S.simple_implemented i)

variable [Infinite K]

theorem toSimple (hs : d.RootSupport) (hd : d.NoDouble) (ha : a ∈ d.roots) :
    ∃ (i : Node d) (u : (Module.End L M)ˣ), u ∈ S.group ∧
      (∀ X, S.Shift a X → S.Shift i.val (conj u X)) ∧
      (∀ X, S.Shift (-a) X → S.Shift (-i.val) (conj u X)) := by
  refine root_induction (P := fun a => ∃ (i : Node d) (u : (Module.End L M)ˣ), u ∈ S.group ∧
        (∀ X, S.Shift a X → S.Shift i.val (conj u X)) ∧
        (∀ X, S.Shift (-a) X → S.Shift (-i.val) (conj u X))) hs hd ?_ ?_ ha
  · intro i
    exact ⟨i,1,S.group.one_mem,fun _ h => by rwa [conj_one],fun _ h => by rwa [conj_one]⟩
  · intro i b _ _ ih
    obtain ⟨j,u,hu,hp,hn⟩ := ih
    obtain ⟨v,hv,he⟩ := S.mirror i
    refine ⟨j,u*v,S.group.mul_mem hu hv,fun X h => ?_,fun X h => ?_⟩
    · rw [conj_mul];exact hp _ (he _ _ h)
    rw [conj_mul];apply hn
    simpa only [map_neg] using he _ _ h

theorem fromSimple (hs : d.RootSupport) (hd : d.NoDouble) (ha : a ∈ d.roots) :
    ∃ (i : Node d) (u : (Module.End L M)ˣ), u ∈ S.group ∧
      S.Shift a (conj u (S.rise i)) ∧ S.Shift (-a) (conj u (S.fall i)) := by
  refine root_induction (P := fun a => ∃ (i : Node d) (u : (Module.End L M)ˣ), u ∈ S.group ∧
        S.Shift a (conj u (S.rise i)) ∧ S.Shift (-a) (conj u (S.fall i))) hs hd ?_ ?_ ha
  · intro i
    exact ⟨i,1,S.group.one_mem,by rw [conj_one];exact S.rise_shift i,
      by rw [conj_one];exact S.fall_shift i⟩
  · intro i b _ _ ih
    obtain ⟨j,u,hu,hp,hn⟩ := ih
    obtain ⟨v,hv,he⟩ := S.mirror i
    refine ⟨j,v*u,S.group.mul_mem hv hu,?_,?_⟩
    · rw [conj_mul]
      have hh := he _ _ hp
      rwa [← mul_apply_eq_comp,d.reflection_involution _ (nodeRoot i),one_apply_eq_self] at hh
    rw [conj_mul]
    have hh := he _ _ hn
    rwa [map_neg,← mul_apply_eq_comp,d.reflection_involution _ (nodeRoot i),one_apply_eq_self] at hh

#print axioms toSimple
#print axioms fromSimple
end PhaseTwo.Manuscript.Forms.Construction.Operators
