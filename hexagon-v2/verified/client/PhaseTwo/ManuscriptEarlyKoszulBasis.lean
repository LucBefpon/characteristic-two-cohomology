import PhaseTwo.ManuscriptEarlyKoszulGenerated

/-! # Finite generators of a multigraded module in prescribed degrees -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CommRing A] [Algebra K A]
variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}
variable {B : Type} [AddCommGroup B] [Module K B] [Module A B] [IsScalarTower K A B]

variable (M : Parts R B) (r : ℕ)

def labels (I : Type) [Fintype I] (r : ℕ) : Finset (D I) :=
  (box I r).filter (fun a => size a ≤ r)

theorem mem_labels : a ∈ labels I r ↔ 0 ≤ a ∧ size a ≤ r := by
  rw [labels,Finset.mem_filter]
  exact ⟨fun h => ⟨box_nonneg h.1,h.2⟩,fun h => ⟨box_mem h.1 h.2,h.2⟩⟩

def family (a : D I) : Module.Basis (Fin (Module.finrank K (M a))) K (M a) :=
  let := M.finite a
  Module.finBasis _ _

def bases : Slots I where
  idx := Σ a : labels I r, Fin (Module.finrank K (M a.val))
  deg i := i.1.val
  nn i := ((mem_labels _).mp i.1.property).1

omit [IsScalarTower K A B] in
theorem bases_bound : (bases M r).Bound r := by
  intro i
  exact ((mem_labels r).mp i.1.property).2

def gen (i : (bases M r).idx) : B := (family M i.1.val i.2).val

omit [IsScalarTower K A B] in
theorem gen_mem (i : (bases M r).idx) : gen M r i ∈ M ((bases M r).deg i) :=
  (family M _ _).property

omit [IsScalarTower K A B] in
theorem gen_ne (i : (bases M r).idx) : gen M r i ≠ 0 :=
  fun e => (family M _).ne_zero i.2 (Subtype.ext e)

def send (U : Type) [Fintype U] (v : U → B) : (U → A) →ₗ[A] B where
  toFun x := ∑ i, x i • v i
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' u x := by simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

def present : ((bases M r).idx → A) →ₗ[A] B := send _ (gen M r)

omit [IsScalarTower K A B] in
theorem present_mem {x : (bases M r).idx → A} (hx : x ∈ free R (bases M r) a) :
    present M r x ∈ M a := by
  apply Submodule.sum_mem
  intro i _
  exact M.mul_at (rows_iff.mp hx i) (gen_mem M r i) (by abel)

omit [IsScalarTower K A B] in
theorem present_single (i : (bases M r).idx) (u : A) :
    present M r (Pi.single i u) = u • gen M r i := by
  change ∑ j, (Pi.single i u : (bases M r).idx → A) j • gen M r j = _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),Pi.single_eq_same]
  exact fun j _ hj => by rw [Pi.single_eq_of_ne hj,zero_smul]

end
end PhaseTwo.Manuscript.Koszul
