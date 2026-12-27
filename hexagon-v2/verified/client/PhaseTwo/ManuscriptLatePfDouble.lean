import PhaseTwo.ManuscriptLatePfWitness

/-! # Proposition 12.1, doubling columns proves linear independence -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable {m d w : ℕ} {M : AddSubgroup R} {z : R} {A B D I H U : Col n}
variable {alt : Bool} {L : Text n}

theorem in_doubled : I ∈ columns (duplicate L) ↔ I ∈ L := by
  induction L with
  | nil => simp [duplicate,columns]
  | cons H L ih =>
    change I ∈ H::H::columns (duplicate L) ↔ _
    simp [ih]

theorem ordered_doubled (h : L.Pairwise Before) :
    (columns (duplicate L)).Pairwise Before := by
  induction L with
  | nil => simp [duplicate,columns]
  | cons H L ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp h
    have he (I) (hi : I ∈ columns (duplicate L)) : Before H I := ha I (in_doubled.mp hi)
    change (H::H::columns (duplicate L)).Pairwise Before
    refine List.pairwise_cons.mpr ⟨?_,List.pairwise_cons.mpr ⟨he,ih hb⟩⟩
    intro I hi
    rcases List.mem_cons.mp hi with rfl|ht
    · exact ⟨le_rfl,fun _ => le_rfl⟩
    exact he I ht

def double (x : Tableau n r alt) : Minors.Tableau n r :=
  ⟨duplicate x.val,x.property.valid.legal,fun I hi =>
    let hh := x.property.allowed I (in_doubled.mp hi)
    ⟨hh.1,hh.2.1⟩,ordered_doubled x.property.ordered⟩

theorem double_injective : Function.Injective (double (n := n) (r := r) (alt := alt)) := by
  intro x y h
  have hh : duplicate x.val = duplicate y.val := congrArg Subtype.val h
  exact Subtype.ext (by rw [← recover x.val,hh,recover])

variable (K) [CharP K 2]

theorem independent (n r : ℕ) (alt : Bool) :
    LinearIndependent K (productAt (r := r) (alt := alt)
      (pointP (witness K n r)) (pointV (witness K n r) alt)) := by
  have he : productAt (r := r) (alt := alt) (pointP (witness K n r)) (pointV (witness K n r) alt) =
      Minors.productAt (witness K n r) ∘ double := by
    funext t
    exact word_entry (witness_equations K n r).1 alt t.val
      (fun I hi => (t.property.allowed I hi).2.2)
  rw [he]
  exact (Minors.independent K n r).comp _ double_injective

end
end PhaseTwo.ManuscriptLate.Pf
