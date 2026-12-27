import PhaseTwo.ManuscriptLatePfScale

/-! # Proposition 12.1, even exponents on the frame variables -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
open CharTwo.Symbol.Jets CharTwo.AffineGroup.DualTest
open MvPolynomial (X aeval)
variable [CharP K 2]
open Minors (Exponent)

theorem coeff_even {p : Polynomial (MvPolynomial α K)} (i : α)
    (h : ∀ (R : Type) [CommRing R] [Algebra K R] [CharP R 2] (u : R), u ^ 2 = 1 →
      Polynomial.mapAlgHom (rescale K i u) p = Polynomial.mapAlgHom (rescale K i (1 : R)) p)
    {s : α →₀ ℕ} {j : ℕ} (hs : (p.coeff j).coeff s ≠ 0) : Even (s i) := by
  have hn : Nontrivial (Trunc K 2) := ⟨⟨_,_,dual_ne K⟩⟩
  let := charP_of_injective_algebraMap (algebraMap K (Trunc K 2)).injective 2
  let u := 1 + epsilon K
  have hu : u ^ 2 = 1 := by
    rw [show u = _ from rfl,CharTwo.add_sq,one_pow,pow_two (epsilon K),epsilon_square,add_zero]
  have he := congrArg (fun q : Polynomial (MvPolynomial α (Trunc K 2)) => (q.coeff j).coeff s)
    (h (Trunc K 2) u hu)
  simp only [Polynomial.coeff_mapAlgHom_apply,coeff_rescale,one_pow,one_mul] at he
  by_contra ho
  obtain ⟨l,hl⟩ := Nat.not_even_iff_odd.mp ho
  rw [hl,pow_succ u,pow_mul u,hu,one_pow,one_mul] at he
  have hk := congrArg (· * algebraMap K (Trunc K 2) (((p.coeff j).coeff s)⁻¹)) he
  rw [mul_assoc,← map_mul,mul_inv_cancel₀ hs,map_one,mul_one] at hk
  have hh : 1 + epsilon K = 1 + 0 := hk.trans (add_zero _).symm
  exact dual_ne K (add_left_cancel hh)

theorem entry_scale [Algebra K R] [CharP R 2] {b : Minors.RankRing K n r}
    (hb : b ∈ Fixed K (ordinary K n r)) (a : Letter n) (l : ℕ) (u : R) (hu : u ^ 2 = 1) :
    Polynomial.mapAlgHom (rescale K (.inl (a,l)) u) (frameMap K n r b) =
      Polynomial.mapAlgHom (rescale K (.inl (a,l)) (1:R)) (frameMap K n r b) := by
  let i : Minors.Var n := .inl (a,l)
  let x := rescale K i (1:R)
  let y := rescale K i u
  apply transport_fixed K hb
  · exact map_square (x := x.toRingHom) (y := y.toRingHom) (rescale_square i u hu)
  · simp [Polynomial.coe_mapAlgHom]
  intro j
  have he : diagonal K n j = X (.inr j) := rfl
  simp [Polynomial.coe_mapAlgHom,he,rescale]

theorem entry_even (K : Type) [Field K] [CharP K 2] {b : Minors.RankRing K n r}
    (hb : b ∈ Fixed K (ordinary K n r)) (a : Letter n) (l : ℕ) {s : Exponent n} {j : ℕ}
    (hs : ((frameMap K n r b).coeff j).coeff s ≠ 0) : Even (s (.inl (a,l))) := by
  exact coeff_even (p := frameMap K n r b) (.inl (a,l)) (fun _ _ _ _ => entry_scale hb a l) hs

end
end PhaseTwo.ManuscriptLate.Pf
