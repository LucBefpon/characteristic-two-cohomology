import CharTwo.SymbolJetWeights

/-!
# Lifting equivariant jets

In the top convolution each pair has at least one lower index. Its
coefficient is already homogeneous, so the character shift formula
projects the other coefficient to exactly the required weight.
-/
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} (d : F.Data)
    {B : Subgroup (G.Point K)} {a : F.P} {n : ℕ} {q p : ℕ → A →ₗ[K] K}

theorem extract_pair (hw : F.JetWeight a n p) {i : ℕ} (hi : i < n) (j : ℕ) (x y : A) :
    Lattice.extract K (jetWeight a (i+j))
      (fun t => p i (G.diagonal (F.T.τ t) x) * p j (G.diagonal (F.T.τ t) y)) =
        d.projectJet a p i x * d.projectJet a p j y := by
  have he := d.projectJet_eq hw (p := p) (fun _ _ => rfl) i hi
  rw [he,jetWeight_add]
  have ht (t : TorusPoints K F.rank) : p i (G.diagonal (F.T.τ t) x) *
      p j (G.diagonal (F.T.τ t) y) = p i x *
        ((character (jetWeight a i) t : K) * p j (G.diagonal (F.T.τ t) y)) := by
    rw [hw i hi,mul_comm _ (p i x),mul_assoc]
  simp only [ht,extract_mul,d.extract_shift d.diagonal_split]
  rfl

theorem projectJet_mul (hp : SubgroupJet B (n+1) p) (hw : F.JetWeight a n p)
    (hn : 0 < n) (i : ℕ) (hi : i < n+1) (x y : A) :
    d.projectJet a p i (x*y) =
      ∑ u ∈ Finset.antidiagonal i, d.projectJet a p u.1 x * d.projectJet a p u.2 y := by
  rw [d.projectJet_extract]
  have he : (fun t => p i (G.diagonal (F.T.τ t) (x*y))) =
      ∑ u ∈ Finset.antidiagonal i,
        fun t => p u.1 (G.diagonal (F.T.τ t) x) * p u.2 (G.diagonal (F.T.τ t) y) := by
    funext t
    rw [Finset.sum_apply,G.diagonal_apply,map_mul,hp.mul i hi]
    rfl
  rw [he,map_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hs := Finset.mem_antidiagonal.mp hu
  rw [← hs]
  rcases (show u.1 < n ∨ u.2 < n by omega) with h|h
  · exact d.extract_pair hw h _ _ _
  · rw [add_comm,mul_comm]
    conv_lhs => enter [2,t]; rw [mul_comm]
    exact d.extract_pair hw h _ _ _

theorem projectJet_jet (hb : F.T.τ.range ≤ B) (hp : SubgroupJet B (n+1) p)
    (hw : F.JetWeight a n p) (hn : 0 < n) :
    SubgroupJet B (n+1) (d.projectJet a p) := by
  refine ⟨fun x => ?_,?_,d.projectJet_mul hp hw hn,d.projectJet_vanishes hb hp a⟩
  · rw [d.projectJet_eq hw (fun _ _ => rfl) 0 hn,hp.zero]
  intro i hi
  by_cases he : i = 0
  · rw [d.projectJet_eq hw (fun _ _ => rfl) i (he ▸ hn),hp.one i hi]
  rw [d.projectJet_extract,ite_eq_right he]
  have hz (t : TorusPoints K F.rank) : p i (G.diagonal (F.T.τ t) 1) = 0 := by
    rw [G.diagonal_apply,map_one,hp.one i hi,ite_eq_right he]
  rw [show (fun t => p i (G.diagonal (F.T.τ t) 1)) = 0 from funext hz,map_zero]

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

include d in
theorem lift_weight (hb : F.T.τ.range ≤ B) (hc : G.Connected (B : Set (G.Point K)))
    (hn : 0 < n) (hq : SubgroupJet B n q) (hw : F.JetWeight a n q) :
    ∃ p : ℕ → A →ₗ[K] K, SubgroupJet B (n+1) p ∧ F.JetWeight a (n+1) p ∧
      ∀ i, i < n → p i = q i := by
  obtain ⟨p,hp,hl⟩ := hq.lift hc hn
  have hw' : F.JetWeight a n p := by
    intro i hi t x
    rw [hl i hi,hw i hi]
  exact ⟨_,d.projectJet_jet hb hp hw' hn,d.projectJet_weight _ _ _,d.projectJet_eq hw hl⟩

end
end CharTwo.AffineGroup.Flag.Data
