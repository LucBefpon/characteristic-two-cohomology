import PhaseTwo.ManuscriptLatePfAltFourth

/-! # Proposition 12.1, exponent restrictions on alternating invariants -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable [CharP K 2] {b : AltRing K n r}
open MvPolynomial (X)

theorem alt_entry_scale [Algebra K R] [CharP R 2]
    (hb : b ∈ Fixed K (alternating K n r)) (a : Letter n) (l : ℕ) (u : R) (hu : (u^2)^2 = 1) :
    Polynomial.mapAlgHom (rescale K (.inl (a,l)) u) (altFrame K n r b) =
      Polynomial.mapAlgHom (rescale K (.inl (a,l)) (1:R)) (altFrame K n r b) := by
  let i : Minors.Var n := .inl (a,l)
  let x := rescale K i (1:R)
  let y := rescale K i u
  refine transport_alt K hb _ _ ?_ ?_ (fun _ => 1) (fun _ => one_pow _) ?_
  · exact map_fourth (x := x.toRingHom) (y := y.toRingHom) (rescale_fourth i u hu)
  · simp [Polynomial.coe_mapAlgHom]
  intro j
  have he : diagonal K n j = X (.inr j.val) := rfl
  simp [Polynomial.coe_mapAlgHom,he,rescale]

theorem alt_diag_scale [Algebra K R] [CharP R 2]
    (hb : b ∈ Fixed K (alternating K n r)) (l : ℕ) (u : R) (hu : u^2 = 1) :
    Polynomial.mapAlgHom (rescale K (.inr l) u) (altFrame K n r b) =
      Polynomial.mapAlgHom (rescale K (.inr l) (1:R)) (altFrame K n r b) := by
  let i : Minors.Var n := .inr l
  let x := rescale K i (1:R)
  let y := rescale K i u
  let c := fun j : Fin n => Polynomial.C (MvPolynomial.C (σ := Minors.Var n)
    (if j.val = l then u else 1))
  refine transport_alt K hb _ _ ?_ ?_ c ?_ ?_
  · exact map_fourth (x := x.toRingHom) (y := y.toRingHom)
      (rescale_fourth i u (by rw [hu,one_pow]))
  · simp [Polynomial.coe_mapAlgHom]
  · intro j
    unfold c
    rw [← map_pow,← map_pow]
    split <;> simp [hu]
  intro j
  have he : diagonal K n j = X (.inr j.val) := rfl
  simp [Polynomial.coe_mapAlgHom,he,rescale,c]

theorem alt_exponents (hb : b ∈ Fixed K (alternating K n r)) {s : Exponent n} {j : ℕ}
    (hs : ((altFrame K n r b).coeff j).coeff s ≠ 0) :
    (∀ a l, 4 ∣ s (.inl (a,l))) ∧ (∀ l, 2 ∣ s (.inr l)) :=
  ⟨fun a l => coeff_fourth (p := altFrame K n r b) (.inl (a,l))
    (fun _ _ _ _ => alt_entry_scale hb a l) hs,
    fun l => even_iff_two_dvd.mp (coeff_even (p := altFrame K n r b) (.inr l)
      (fun _ _ _ _ => alt_diag_scale hb l) hs)⟩

end
end PhaseTwo.ManuscriptLate.Pf
