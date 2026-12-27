import PhaseTwo.ManuscriptEarlySpecialMiddleIdentity

/-! # Enumerating middle minors in characteristic two -/

namespace PhaseTwo.Manuscript.Special
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}

open CharTwo.Lattice

variable {α : Type} [Fintype α] [DecidableEq α] {s : ℕ}

theorem enum_det [CharP K 2] (a b : α ≃ Fin s) (A : Matrix (Fin s) (Fin s) K) :
    (A.submatrix a b).det = A.det := by
  have he : b = a.trans (a.symm.trans b) := by ext;simp
  rw [he]
  change ((A.submatrix id (a.symm.trans b)).submatrix a a).det = _
  rw [Matrix.det_submatrix_equiv_self,Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign (a.symm.trans b)) with hh|hh <;>
    simp [hh,CharTwo.neg_eq]

omit [DecidableEq α] in
theorem enumerate {a : Finset (I n)} (ha : a.card = s) (hc : Fintype.card α = s)
    (p : α → I n) (hp : Function.Injective p) (h : ∀ i, p i ∈ a) :
    ∃ e : α ≃ Fin s, ∀ i, p i = a.orderEmbOfFin ha (e i) := by
  let f : α → ↥a := fun i => ⟨p i,h i⟩
  have hf : Function.Injective f := fun _ _ e => hp (congrArg Subtype.val e)
  have hb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,by rw [Fintype.card_coe,hc,ha]⟩
  let e := Equiv.ofBijective f hb
  let b := (a.orderIsoOfFin ha).toEquiv
  refine ⟨e.trans b.symm,fun i => ?_⟩
  exact congrArg Subtype.val (b.apply_symm_apply (e i)).symm

theorem as_middle [CharP K 2] (h : 2*s = n+1) (Y : MatrixN n K)
    {a : Finset (I n)} (ha : a.card = s) (hc : Fintype.card α = s)
    {p q : α → I n} (hp : Function.Injective p) (hq : Function.Injective q)
    (h1 : ∀ i, p i ∈ a) (h2 : ∀ i, q i ∉ a) :
    (Y.submatrix p q).det = mixed h Y ha ha := by
  obtain ⟨e,he⟩ := enumerate ha hc p hp h1
  obtain ⟨f,hf⟩ := enumerate (compl_card h ha) hc q hq (fun i => Finset.mem_compl.mpr (h2 i))
  rw [mixed,← enum_det e f]
  congr 1
  ext i j
  rw [Matrix.submatrix_apply,Matrix.submatrix_apply,Matrix.submatrix_apply,he,hf]

end
end PhaseTwo.Manuscript.Special
