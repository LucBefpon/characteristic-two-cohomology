import PhaseTwo.ManuscriptSteinbergCharacter
import PhaseTwo.ManuscriptSteinbergTriangular

/-! # Highest monomials of products of fundamental traces -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

structure Peak (d : F.Data) (a : F.P) (p : F.P →₀ K) : Prop where
  main : p a = 1
  below : ∀ b, d.height a ≤ d.height b → b ≠ a → p b = 0

namespace Peak
variable {a : F.P} {q : F.P →₀ K}

theorem shift (h : Peak d a q) {V : Highest F} (ht : V.IsTop d) :
    Peak d (a + V.wt V.top) (V.shifted q) := by
  have small (b : F.P) (hb : d.height (a + V.wt V.top) ≤ d.height b)
      (i : V.I) (hi : i ≠ V.top) : q (b - V.wt i) = 0 := by
    have he : d.height (b - V.wt i) = d.height b - d.height (V.wt i) :=
      Lattice.sub_pair _ _ _
    rw [d.height_add] at hb
    have hl := ht i hi
    have hh : d.height a < d.height (b - V.wt i) := by omega
    exact h.below _ hh.le (fun hn => hh.ne' (congrArg d.height hn))
  constructor
  · rw [V.shifted_apply,Finset.sum_eq_single V.top,add_sub_cancel_right,h.main]
    · exact fun i _ hi => small _ le_rfl i hi
    · exact fun hx => (hx (Finset.mem_univ _)).elim
  intro b hb hne
  rw [V.shifted_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i = V.top
  · subst i
    refine h.below _ ?_ (fun he => hne (sub_eq_iff_eq_add.mp he))
    rw [d.height_add] at hb
    change d.height a ≤ Lattice.pair (b - V.wt V.top) d.twiceRho
    rw [Lattice.sub_pair]
    exact le_sub_iff_add_le.mpr hb
  exact small b hb i hi

theorem zero (d : F.Data) : Peak d 0 (Finsupp.single 0 1) where
  main := Finsupp.single_eq_same
  below _ _ hb := Finsupp.single_eq_of_ne hb

end Peak

namespace Family
variable {D : System d} (V : Family D)

def generated : Subalgebra K A := Algebra.adjoin K (Set.range (fun i => (V.rep i).tr))

def Attains (a : F.P) : Prop :=
  ∃ (p : F.P →₀ K) (f : A), Represents F p f ∧ f ∈ V.generated ∧ Peak d a p

theorem attained_zero : V.Attains 0 := by
  refine ⟨Finsupp.single 0 1,1,⟨fun _ _ => by rw [map_one,map_one],fun t => ?_⟩,
    V.generated.one_mem,Peak.zero d⟩
  rw [map_one,evaluate,Finsupp.linearCombination_single,one_smul,character_zero,Units.val_one]

theorem attained_add {a : F.P} (ha : V.Attains a) (i : Fin F.rank) :
    V.Attains (a + D.ω i) := by
  obtain ⟨q,f,hq,hf,hp⟩ := ha
  rw [← V.highest i]
  refine ⟨_,_,(V.rep i).shifted_rep hq,V.generated.mul_mem hf ?_,hp.shift (V.top i)⟩
  exact Algebra.subset_adjoin ⟨i,rfl⟩

theorem attained {a : F.P} (ha : D.Positive a) : V.Attains a := by
  suffices ∀ s : Finset (Fin F.rank), V.Attains (∑ i ∈ s, D.pairingAt a i • D.ω i) by
    have h := this Finset.univ
    rw [show (∑ i, D.pairingAt a i • D.ω i) = a from D.basis a] at h
    exact h
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact V.attained_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,add_comm,← Int.toNat_of_nonneg (ha i),natCast_zsmul]
    generalize (D.pairingAt a i).toNat = n
    induction n with
    | zero => rw [zero_smul,add_zero];exact ih
    | succ n hs => rw [succ_nsmul,← add_assoc]; exact V.attained_add hs i

end Family

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
