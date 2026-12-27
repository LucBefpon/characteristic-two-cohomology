import RealizationDiagonal
import CharTwo.LocalTorusDiagonal

/-! # Diagonal tests on vectors and on endomorphisms -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction.Operators
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice Module.End
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data}
  {L M : Type} [Field L] [AddCommGroup M] [Module L M] (S : Operators d L M)
  {a b : F.P} {X : Module.End L M} {x : M}

theorem pure_basis [Module.Finite L M] :
    ∃ (b : Module.Basis (Fin (Module.finrank L M)) L M) (w : Fin (Module.finrank L M) → F.P),
      ∀ i, PureWeight S.D (w i) (b i) := by
  let P := {x : M | ∃ a, PureWeight S.D a x}
  have he : Submodule.span L P = ⊤ :=
    S.generate _ (fun a x hx => Submodule.subset_span ⟨a,hx⟩)
  obtain ⟨b,hb⟩ := Torus.choose_basis P (le_of_eq he.symm) (Module.finBasis L M)
  choose w hw using fun i => (show ∃ a, PureWeight S.D a (b i) from hb i)
  exact ⟨b,w,hw⟩

theorem mul_conj (u : (Module.End L M)ˣ) (Y : Module.End L M) :
    conj u Y * u.val = u.val * Y := by
  rw [conj_apply,mul_assoc,Units.inv_mul,mul_one]

variable [Module.Finite L M]

theorem pure_test {I : Type} (test : I → F.P → L)
    (sep : ∀ b c, (∀ i, test i b = test i c) → b = c)
    (h : ∀ i, S.D (test i) x = test i a • x) : PureWeight S.D a x := by
  obtain ⟨b,w,hw⟩ := S.pure_basis
  have row (i) (f : F.P → L) : b.coord i (S.D f x) = f (w i) * b.coord i x := by
    have e : (b.coord i).comp (S.D f) = f (w i) • b.coord i := by
      apply b.ext
      intro j
      rw [LinearMap.comp_apply,hw j f,map_smul,LinearMap.smul_apply,Module.Basis.coord_apply,
        Module.Basis.repr_self]
      by_cases h : j = i
      · subst j;rfl
      rw [Finsupp.single_eq_of_ne (Ne.symm h),smul_zero,smul_zero]
    exact LinearMap.congr_fun e x
  intro f
  apply b.ext_elem
  intro i
  change b.coord i _ = b.coord i _
  rw [row,map_smul,smul_eq_mul]
  by_cases hz : b.coord i x = 0
  · rw [hz,mul_zero,mul_zero]
  have e : w i = a := by
    apply sep
    intro j
    exact mul_right_cancel₀ hz ((row i (test j)).symm.trans (by rw [h,map_smul,smul_eq_mul]))
  rw [e]

theorem pure_of_H [CharZero L] (h : ∀ y, S.H y x = (Lattice.pair a y : L) • x) :
    PureWeight S.D a x := by
  apply S.pure_test (fun y c => (Lattice.pair c y : L)) _ h
  intro b c he
  funext i
  have hi := he (unitVector i)
  rw [pair_unit,pair_unit] at hi
  exact_mod_cast hi

theorem pure_of_torus [Infinite L] (h : ∀ t, (S.torus t).val x = (character a t : L) • x) :
    PureWeight S.D a x := by
  apply S.pure_test (a := a) (fun (t : TorusPoints L F.rank) c => (character c t : L)) _ h
  intro b c he
  by_contra hn
  obtain ⟨t,ht⟩ := Lattice.separate (K := L) hn
  exact ht (Units.ext (he t))

theorem shift_of_character [Infinite L]
    (h : ∀ t, conj (S.torus t) X = (character a t : L) • X) : S.Shift a X := by
  intro b x hx
  apply S.pure_of_torus
  intro t
  have hh := mul_conj (S.torus t) X
  rw [h] at hh
  rw [← mul_apply_eq_comp,← hh,smul_mul_assoc,LinearMap.smul_apply,mul_apply_eq_comp,
    S.torus_apply _ hx,map_smul,smul_smul,mul_comm,← Units.val_mul,← character_add]

#print axioms pure_of_H
#print axioms shift_of_character
end PhaseTwo.Manuscript.Forms.Construction.Operators
