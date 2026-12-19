import CharTwo.FlagChoices
import CharTwo.LocalTorusOpposite

/-!
# Theorems A and B of the characteristic-two manuscript

These are the propositions of TheoremA and TheoremB, with existence
of the indexing choices proved as a separate assertion. The base
field here is algebraically closed of characteristic two. The field
extension corollary has its own statement TheoremAFields.
-/
namespace CharTwo
open AffineGroup
set_option autoImplicit false

theorem flag_existence : FlagExistence := by
  intro K _ _ _ A _ _ _ G red
  obtain ⟨_,T,ht⟩ := Torus.exists_maximal G
  exact T.flag_exists ht (T.structureCriteria red ht) red

theorem root_data_existence : RootDataExistence := choices_of_flags flag_existence

theorem theoremA : TheoremA := theoremA_of_flags flag_existence

theorem theorems : TheoremA ∧ TheoremB := ⟨theoremA,theoremB⟩

theorem verified : RootDataExistence ∧ TheoremA ∧ TheoremB :=
  ⟨root_data_existence,theorems⟩

end CharTwo

#print axioms CharTwo.flag_existence
#print axioms CharTwo.root_data_existence
#print axioms CharTwo.theoremA
#print axioms CharTwo.theoremB
#print axioms CharTwo.theorems
#print axioms CharTwo.verified
