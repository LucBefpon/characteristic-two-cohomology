import CharTwo.VertexResidueTrace
import CharTwo.VertexDuality
import CharTwo.VertexDualBelow

/-!
# Changing parameters in a symmetric free presentation

The ordinary multiplication trace is perfect on the quotient by all
separate powers of the old parameters. When those powers belong to the
new parameter ideal the Koszul multiplier transfers the trace and
proves regularity of the new system simultaneously.
-/

noncomputable section
namespace CharTwo.Vertex.Duality

open Free Regular Stage.Residue
set_option autoImplicit false

variable {σ B K R ι : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {m : ℕ} [Fintype σ] [Fintype B]
    {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}
    (P : Presentation K (Degree U) d w r g)
    (G : Grading (algebraMap K R) (Degree U)) {b : B} {τ : B ≃ B}

include P G in
theorem perfect_powers [IsDomain R] (ht : ∀ j, w j + w (τ j) = w b) (hm : 0 < m) :
    Regular.Perfect K (powerIdeal r Finset.univ m) := by
  refine ⟨trace P b m,fun _ hx => trace_zero P b hm hx,fun x hx => power_of_coeff_zero P ?_⟩
  intro j a ha
  obtain ⟨j,rfl⟩ := τ.surjective j
  let c := corner σ m - a
  have hac : a+c = corner σ m := add_tsub_cancel_of_le (corner_le ha)
  obtain ⟨y,hy⟩ := P.pairing_surjective G ht (word r g (j,c))
  rw [← trace_coordinate P hac hy,mul_comm,hx]

variable [Fintype ι] {s : ι → R}

omit [Fintype B] in
include P in
theorem sequence_of_powers (h : ∀ i, r i^m ∈ generated s Finset.univ) :
    Sequence s (powerIdeal r Finset.univ m) ⊥ (Fintype.card σ) := by
  classical
  suffices aux : ∀ T : Finset σ, Sequence s (powerIdeal r Finset.univ m)
      (powerIdeal r (Finset.univ \ T) m) T.card by
    simpa only [Finset.sdiff_self,Finset.card_univ,power_empty] using aux Finset.univ
  intro T
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.sdiff_empty,Finset.card_empty]
    exact Sequence.done
  | insert i T hi ih =>
    rw [Finset.sdiff_insert,Finset.card_insert_of_notMem hi]
    let S := (Finset.univ \ T).erase i
    have hm : i ∉ S := Finset.notMem_erase _ _
    have he : insert i S = Finset.univ \ T :=
      Finset.insert_erase (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩)
    apply Sequence.step (J := powerIdeal r (insert i S) m) (h i) _ (he.symm ▸ ih)
    exact ⟨generated_mono _ (Finset.subset_insert _ _),fun _ => power_insert,
      fun _ hx => power_regular P hm hx⟩

include P G in
theorem regular_trace [IsDomain R] [CharP K 2] [DecidableEq ι]
    (ht : ∀ j, w j + w (τ j) = w b) (hm : 0 < m)
    (h : ∀ i, r i^m ∈ generated s Finset.univ) (he : Fintype.card σ = Fintype.card ι)
    {H : ℤ → R → Prop} (L : Grading (algebraMap K R) H) {e : ℕ}
    (hs : System K H e s) (hc : Connected K H) :
    Chain s ∅ ∧ ∃ N, PairingAt K s H N := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap K R) 2 (by decide)
  let := hs.finite_residue
  have hseq := sequence_of_powers P h
  rw [he] at hseq
  have hx : 0 < (e : ℤ) := by exact_mod_cast hs.pos
  exact ⟨hseq.chain L hx hs.degree,
    ((perfect_powers P G ht hm).change hseq).homogeneous L hc hx hs.degree⟩

end CharTwo.Vertex.Duality
