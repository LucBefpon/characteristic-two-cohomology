import SpinCliffordGeneration

/-!
# Parity detects the special component of a normalizer element

A product of an odd number of symmetries in even dimension anticommutes
in the graded sense detected by delta. In odd dimension the radical gives
a symmetry with trivial action. Neither argument uses determinants.
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
variable {n : ℕ} {alt : Bool} {K : Type} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem radical_mirror (t : Tail false) :
    mirror (Z K n t) 1 = 1 := by
  apply Matrix.mulVec_injective
  funext x
  rw [move,B_comm,B_Z,mul_zero,zero_smul,add_zero,Matrix.one_mulVec]

theorem odd_mirror {v : Space n false K} (hv : form v = 1) :
    SO.Special (mirror v 1) := by
  have h := two_mirrors hv (q_Z (R := K) (n := n) (alt := false) ⟨0,by decide⟩)
  rwa [radical_mirror,mul_one] at h

def EvenBlock (alt : Bool) (P : Mat n K) := alt = true → delta P = 0

def OddBlock (alt : Bool) (P : Mat n K) := alt = true ∧ delta P = P

theorem Chain.parity {g : End n alt K} (h : Chain g) :
    ∃ P : Mat n K, Realizes P g ∧
      ((EvenBlock alt P ∧ SO.Special g) ∨
       (OddBlock alt P ∧ ∃ (x : Space n alt K) (k : End n alt K),
          form x = 1 ∧ SO.Special k ∧ g = mirror x 1 * k)) := by
  induction h with
  | one =>
    exact ⟨_,Realizes.one,.inl ⟨fun _ => (delta_zero_iff _).mpr (Commute.one_right _),special_one⟩⟩
  | @step g v hv _ ih =>
    obtain ⟨P,hp,hc⟩ := ih
    refine ⟨_,(mirror_realizes v hv).mul hp,?_⟩
    rcases hc with ⟨he,hg⟩ | ⟨⟨e,ho⟩,x,k,hx,hk,rfl⟩
    · cases alt
      · exact .inl ⟨(fun h => by cases h),special_mul (odd_mirror hv) hg⟩
      right
      refine ⟨⟨rfl,?_⟩,v,g,hv,hg,rfl⟩
      rw [delta_mul,delta_phi,he rfl,mul_zero,add_zero]
    subst alt
    left
    rw [← mul_assoc]
    exact ⟨fun _ => by rw [delta_mul,delta_phi,ho,twice K],special_mul (two_mirrors hv hx) hk⟩

theorem Chain.realizer {g : End n alt K} (h : Chain g) : ∃ P : Mat n K, Realizes P g := by
  obtain ⟨P,hp,_⟩ := h.parity
  exact ⟨P,hp⟩

variable [IsAlgClosed K]

theorem Realizes.parity_cases {P : Mat n K} {g : End n alt K} (h : Realizes P g) :
    (EvenBlock alt P ∧ SO.Special g) ∨ OddBlock alt P := by
  obtain ⟨Q,hq,e⟩ := (factor h.orthogonal).parity
  rw [h.unique hq]
  exact e.imp_right And.left

theorem Realizes.special {P : Mat n K} {g : End n alt K} (h : Realizes P g)
    (he : alt = true → Commute (parity n K) P) : SO.Special g := by
  rcases h.parity_cases with ⟨_,hs⟩ | ⟨ha,hp⟩
  · exact hs
  have hz : P = 0 := hp.symm.trans ((delta_zero_iff P).mpr (he ha))
  have hh := h.left
  rw [hz,mul_zero] at hh
  exact (zero_ne_one hh).elim

theorem field_spin (z : Spin n alt K) :
    ∃! g : End n alt K, Realizes (coord z) g ∧ SO.Special g := by
  obtain ⟨g,hg,hu⟩ := vector_exists z
  exact ⟨g,⟨hg,hg.special ((pair_criterion _).mp (coord_mem z))⟩,fun k hk => hu k hk.1⟩

#print axioms field_spin

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
