import CharTwo.SymbolPairModules
import CharTwo.SymbolPairSections
import CharTwo.CharacterSeries

/-!
# The character identity is independent of presentation and positive pair

Both formal series are transported separately, using the actual Ext and
section weight spaces. The proof on sections reindexes the finite fiber in
each degree. It does not deduce the result from the Ext identity.
-/
namespace CharTwo.AffineGroup.Isomorphism
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} (i : G.Isomorphism H)

namespace Alignment

variable {i} {F : G.Flag} {J : H.Flag} (c : i.Alignment F J)

/-- The group ring is integral, even though the representations are in
characteristic two. -/
def characterRing : AddMonoidAlgebra ℤ J.P ≃ₐ[ℤ] AddMonoidAlgebra ℤ F.P :=
  AddMonoidAlgebra.domCongr ℤ ℤ c.e.toAddEquiv

theorem character_coeff (x : AddMonoidAlgebra ℤ J.P) (a : J.P) :
    (c.characterRing x).coeff (c.e a) = x.coeff a := by
  rw [characterRing,AddMonoidAlgebra.coeff_domCongr]
  exact congrArg x.coeff (c.e.symm_apply_apply a)

def series : Formal.Series (AddMonoidAlgebra ℤ J.P) ≃+*
    Formal.Series (AddMonoidAlgebra ℤ F.P) where
  __ := MvPowerSeries.map c.characterRing.toRingHom
  invFun := MvPowerSeries.map c.characterRing.symm.toRingHom
  left_inv x := by
    change MvPowerSeries.map c.characterRing.symm.toRingHom
      (MvPowerSeries.map c.characterRing.toRingHom x) = x
    apply MvPowerSeries.ext
    intro n
    rw [MvPowerSeries.coeff_map,MvPowerSeries.coeff_map]
    exact c.characterRing.symm_apply_apply _
  right_inv x := by
    change MvPowerSeries.map c.characterRing.toRingHom
      (MvPowerSeries.map c.characterRing.symm.toRingHom x) = x
    apply MvPowerSeries.ext
    intro n
    rw [MvPowerSeries.coeff_map,MvPowerSeries.coeff_map]
    exact c.characterRing.apply_symm_apply _

theorem series_coeff (q : ℕ) (x : Formal.Series (AddMonoidAlgebra ℤ J.P)) :
    MvPowerSeries.coeff (Finsupp.single () q) (c.series x) =
      c.characterRing (MvPowerSeries.coeff (Finsupp.single () q) x) :=
  MvPowerSeries.coeff_map c.characterRing.toRingHom (Finsupp.single () q) x

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (b : F.Data) (d : J.Data) (s : G.Reductive) (t : H.Reductive)

theorem ext_character (q : ℕ) : c.characterRing (d.extChar t q) = b.extChar s q := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro a
  obtain ⟨a,rfl⟩ := c.e.surjective a
  rw [c.character_coeff,d.extChar_coeff,b.extChar_coeff,(c.extWeight s t b d q a).finrank_eq]

theorem cup_character (q : ℕ) : c.characterRing (d.cupChar t q) = b.cupChar s q := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro a
  obtain ⟨a,rfl⟩ := c.e.surjective a
  rw [c.character_coeff,d.cupChar_coeff,b.cupChar_coeff,(c.barWeight s t b d q a).finrank_eq]

theorem section_character (l : d.Λ) :
    c.characterRing (d.nablaChar t l) = b.nablaChar s (c.lambdaEquiv b d t l) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro a
  obtain ⟨a,rfl⟩ := c.e.surjective a
  rw [c.character_coeff,d.nablaChar_coeff,b.nablaChar_coeff,c.lambdaEquiv_val]
  exact congrArg Nat.cast (c.costandardWeight b d s t l.val a).finrank_eq

omit [Algebra.FiniteType K A] in
theorem char_degree (l : d.Λ) : b.charDegree (c.lambdaEquiv b d t l) = d.charDegree l := by
  rw [Flag.Data.charDegree,Flag.Data.charDegree,c.lambdaEquiv_val,c.degree b d t]

theorem ext_series :
    c.series (Formal.sum (d.extChar t) id Formal.locallyFinite_id) =
      Formal.sum (b.extChar s) id Formal.locallyFinite_id := by
  apply Formal.ext
  intro q
  rw [c.series_coeff,Formal.coefficient_id,Formal.coefficient_id,c.ext_character b d s t]

theorem cup_series :
    c.series (Formal.sum (d.cupChar t) id Formal.locallyFinite_id) =
      Formal.sum (b.cupChar s) id Formal.locallyFinite_id := by
  apply Formal.ext
  intro q
  rw [c.series_coeff,Formal.coefficient_id,Formal.coefficient_id,c.cup_character b d s t]

omit [Algebra.FiniteType K A] in
theorem degree_fiber (q : ℕ) (S : Finset d.Λ) (hS : ∀ l, l ∈ S ↔ d.charDegree l = q) :
    ∀ l, l ∈ S.image (c.lambdaEquiv b d t) ↔ b.charDegree l = q := by
  intro l
  obtain ⟨l,rfl⟩ := (c.lambdaEquiv b d t).surjective l
  simp only [Finset.mem_image,(c.lambdaEquiv b d t).injective.eq_iff,exists_eq_right,
    c.char_degree b d t,hS]

theorem section_series :
    c.series (Formal.sum (d.nablaChar t) d.charDegree (d.charDegree_finite t)) =
      Formal.sum (b.nablaChar s) b.charDegree (b.charDegree_finite s) := by
  apply Formal.ext
  intro q
  let S := (d.charDegree_finite t q).toFinset
  have hS : ∀ l, l ∈ S ↔ d.charDegree l = q := fun _ => Set.Finite.mem_toFinset _
  rw [c.series_coeff,Formal.coefficient _ _ _ q S hS,
    Formal.coefficient _ _ _ q _ (c.degree_fiber b d t q S hS),
    Finset.sum_image (c.lambdaEquiv b d t).injective.injOn,map_sum]
  exact Finset.sum_congr rfl fun l _ => c.section_character b d s t l

end Alignment
end
end CharTwo.AffineGroup.Isomorphism
