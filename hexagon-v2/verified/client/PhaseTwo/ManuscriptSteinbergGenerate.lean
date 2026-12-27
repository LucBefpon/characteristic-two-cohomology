import PhaseTwo.ManuscriptSteinbergPeak

/-! # Highest weights generate invariant Laurent characters in every characteristic -/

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

namespace System
variable (D : System d) {p : F.P →₀ K}

theorem maximal (hp : Invariant d p) {a : F.P} (ha : a ∈ p.support)
    (h : ∀ b ∈ p.support, d.height b ≤ d.height a) : D.Positive a := by
  intro i
  have hr : d.rootReflection (D.α i) a ∈ p.support := by
    rw [Finsupp.mem_support_iff,hp _ (D.simple i)]
    exact Finsupp.mem_support_iff.mp ha
  have hh := h _ hr
  rw [reflection_apply,height,Lattice.sub_pair,Lattice.smul_pair,
    ← height,← height] at hh
  by_contra! hi
  have hm : D.pairingAt a i * d.height (D.α i) < 0 :=
    mul_neg_of_neg_of_pos hi (D.positive i)
  unfold pairingAt at hm
  omega

include D in
theorem negative (hp : Invariant d p) (h : ∀ a ∈ p.support, d.height a < 0) : p = 0 := by
  by_contra hn
  obtain ⟨a,ha,hmax⟩ := p.support.exists_max_image d.height (Finsupp.support_nonempty_iff.mpr hn)
  exact (h a ha).not_ge (D.nonnegative (D.maximal hp ha hmax))

end System

namespace Family
variable [Infinite K] {D : System d} (V : Family D)

theorem generate (p : F.P →₀ K) (hp : Invariant d p) (n : ℕ)
    (hle : ∀ a ∈ p.support, d.height a < n) : ∃ f ∈ V.generated, Represents F p f := by
  classical
  induction n generalizing p with
  | zero =>
    rw [Nat.cast_zero] at hle
    rw [D.negative hp hle]
    exact ⟨0,V.generated.zero_mem,fun _ _ => by rw [map_zero,map_zero], fun _ => by rw [map_zero,map_zero]⟩
  | succ n ih =>
    have step (S : Finset F.P) (q : F.P →₀ K) (hq : Invariant d q)
        (hs : ∀ b ∈ q.support, d.height b < n ∨ b ∈ S ∧ d.height b = n) :
        ∃ f ∈ V.generated, Represents F q f := by
      induction S using Finset.induction_on generalizing q with
      | empty =>
        exact ih q hq (fun b hb => (hs b hb).resolve_right fun h => Finset.notMem_empty _ h.1)
      | @insert a S ha ihS =>
        by_cases htop : a ∈ q.support ∧ d.height a = n
        · have hd := D.maximal hq htop.1 (fun b hb => by
            have := hs b hb
            omega)
          obtain ⟨u,h,hrep,hm,hu,hbound⟩ := V.attained hd
          have h' := hq.remove (hrep.invariant d) (q a)
          obtain ⟨f,hf,hg⟩ := ihS _ h' (by
            intro b hb
            rw [Finsupp.mem_support_iff,Finsupp.sub_apply,Finsupp.smul_apply] at hb
            have hba : b ≠ a := by
              rintro rfl
              rw [hu,smul_eq_mul,mul_one,sub_self] at hb
              exact hb rfl
            by_cases hlt : d.height b < n
            · exact Or.inl hlt
            rw [hbound b (by omega) hba,smul_zero,sub_zero] at hb
            obtain ⟨hmem,he⟩ := (hs b (Finsupp.mem_support_iff.mpr hb)).resolve_left hlt
            exact Or.inr ⟨(Finset.mem_insert.mp hmem).resolve_left hba,he⟩)
          exact ⟨_,V.generated.add_mem hf (V.generated.smul_mem hm _),hrep.restore _ hg⟩
        · apply ihS q hq
          intro b hb
          rcases hs b hb with h|⟨h,he⟩
          · exact Or.inl h
          rcases Finset.mem_insert.mp h with rfl|h
          · exact (htop ⟨hb,he⟩).elim
          exact Or.inr ⟨h,he⟩
    refine step p.support p hp fun b hb => ?_
    have := hle b hb
    exact (lt_or_eq_of_le (show d.height b ≤ n by omega)).imp_right (fun e => ⟨hb,e⟩)


theorem generate_all (p : F.P →₀ K) (hp : Invariant d p) :
    ∃ f ∈ V.generated, Represents F p f := by
  apply V.generate p hp (p.support.sup (fun a => (d.height a).toNat) + 1)
  intro a ha
  have hn := Finset.le_sup (f := fun b => (d.height b).toNat) ha
  omega

end Family

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
