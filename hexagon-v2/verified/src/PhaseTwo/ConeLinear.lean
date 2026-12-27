import PhaseTwo.ConeBasic

/-!
# The linear part of a homogeneous tangent comparison
-/
namespace PhaseTwo.Cone
noncomputable section
open CharTwo CharTwo.Symbol Module
open _root_.PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R B C : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {m : Ideal R} {n : Ideal B} {p : Ideal C}
    {x : R →ₐ[K] K} {y : B →ₐ[K] K} {f : R →ₐ[K] B}

open CharTwo.AffineGroup.OrbitRank
variable {u : Tangent m →ₐ[K] Tangent n}

def Comparison.onPiece (h : Comparison u) (q : ℕ) :
    piece K m q →ₗ[K] piece K n q :=
  u.toLinearMap.restrict (fun _ ha => h.graded ha)

theorem Comparison.onto_piece (h : Comparison u) (q : ℕ) :
    Function.Surjective (h.onPiece q) := by
  rintro ⟨a,ha⟩
  obtain ⟨b,hb,hb'⟩ := h.graded.onto h.surjective ha
  exact ⟨⟨b,hb⟩,Subtype.ext hb'⟩

variable [Algebra.FiniteType K R] [Algebra.FiniteType K B]
    {g : Tangent (RingHom.ker x) →ₐ[K] Tangent (RingHom.ker y)}

theorem first_rank (x : R →ₐ[K] K) :
    finrank K (piece K (RingHom.ker x) 1) = finrank K (tangentSpace x) := by
  obtain ⟨e⟩ := jet_equiv K (RingHom.ker x) 1
  have h := (point_rational x).hilbert_succ 1
  rw [point_hilbert_two,point_hilbert_one,← e.finrank_eq] at h
  omega

theorem Comparison.linear (h : Comparison g) (he : EqualAt x y) :
    Function.Bijective (h.onPiece 1) := by
  have := (point_rational x).finite_piece 1
  have := (point_rational y).finite_piece 1
  have hd := (first_rank x).trans (he.dimension.trans (first_rank y).symm)
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr
    (h.onto_piece 1),h.onto_piece 1⟩

omit [Algebra.FiniteType K B] in
theorem Comparison.layer_le (h : Comparison g) (q : ℕ) :
    finrank K (piece K (RingHom.ker y) q) ≤ finrank K (piece K (RingHom.ker x) q) := by
  have := (point_rational x).finite_piece q
  exact LinearMap.finrank_le_finrank_of_surjective (h.onto_piece q)

theorem Comparison.length_le (h : Comparison g) (q : ℕ) :
    Module.length B (B ⧸ (RingHom.ker y)^q) ≤ Module.length R (R ⧸ (RingHom.ker x)^q) := by
  have hq : hilbertSamuel K (RingHom.ker y) q ≤ hilbertSamuel K (RingHom.ker x) q := by
    induction q with
    | zero => rw [hilbert_zero,hilbert_zero]
    | succ q ih =>
      obtain ⟨e⟩ := jet_equiv K (RingHom.ker x) q
      obtain ⟨d⟩ := jet_equiv K (RingHom.ker y) q
      rw [(point_rational y).hilbert_succ,(point_rational x).hilbert_succ,
        ← e.finrank_eq,← d.finrank_eq]
      exact add_le_add ih (Int.ofNat_le.mpr (h.layer_le q))
  rw [(point_rational y).length,(point_rational x).length]
  exact Nat.cast_le.mpr (Int.ofNat_le.mp hq)

end
end PhaseTwo.Cone
