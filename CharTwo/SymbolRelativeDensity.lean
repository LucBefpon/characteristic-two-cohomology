import CharTwo.SymbolRelativeJet
import CharTwo.LocalConnected

/-!
# A density test on connected subgroups

If curves in a subset realize every velocity in the Lie algebra of a
connected subgroup, every function vanishing on the subset has
arbitrarily high order in the subgroup coordinate ring. Connectedness
makes this ring a domain, so the function vanishes on the subgroup.
-/
namespace CharTwo.AffineGroup
open Symbol
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {B : Subgroup (G.Point K)} {S : Set (G.Point K)}

theorem Regular.represent {f : G.Point K → K} (h : G.Regular f) :
    ∃ z : A, ∀ g, f g = g.eval z := by
  obtain ⟨n,a,c,he⟩ := h
  exact ⟨∑ i, c i • a i,fun g => by simp only [he,map_sum,map_smul,smul_eq_mul]⟩

theorem Closed.test {V : Set (G.Point K)} (hc : G.Closed V) {g : G.Point K}
    (h : ∀ z : A, (∀ x ∈ V, x.eval z = 0) → g.eval z = 0) : g ∈ V := by
  by_contra hg
  obtain ⟨f,hf,hn,he⟩ := hc g hg
  obtain ⟨z,hz⟩ := hf.represent
  exact hn ((hz g).trans (h z fun x hx => (hz x).symm.trans (he x hx)))

theorem Connected.prime [IsNoetherianRing A] (hc : G.Connected (B : Set (G.Point K))) :
    (vanishIdeal (B : Set (G.Point K))).IsPrime := by
  have he : vanishIdeal (B : Set (G.Point K)) = SubgroupVariety.vanish (B : Set (G.Point K)) :=
    Ideal.ext fun a => (SubgroupVariety.mem_vanish _ a).symm
  rw [he]
  exact SubgroupVariety.prime B hc

def SubgroupDirections (B : Subgroup (G.Point K)) (S : Set (G.Point K)) : Prop :=
  S ⊆ (B : Set (G.Point K)) ∧ ∀ v ∈ subgroupLie B, Along S v

namespace SubgroupDirections
variable [CharP K 2] [Infinite K] [Algebra.FiniteType K A] {z : A}
  (h : SubgroupDirections B S) (hz : ∀ g ∈ S, g.eval z = 0)
include h hz

theorem order (n : ℕ) :
    ∃ y ∈ G.m ^ n, ∀ g ∈ B, g.eval y = g.eval z := by
  induction n with
  | zero => exact ⟨z,by rw [pow_zero,Ideal.one_eq_top]; trivial,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨x,hx,he⟩ := ih
    obtain ⟨y,hy,he',p,hp,hv,hl⟩ := relative_symbol B hx
    have h₀ : p = 0 := by
      apply polynomial_zero_on_lie (G := G)
      intro v
      rw [← hv]
      obtain ⟨f,hf,hs⟩ := h.2 _ (tangentProjection_mem B v)
      apply (hl f _ hf).vanish
      intro t
      rw [he' _ (h.1 (hs t)),he _ (h.1 (hs t)),hz _ (hs t)]
    rw [h₀,map_zero] at hp
    exact ⟨y,(term_eq_zero_iff (adic G.m) hy).mp hp.symm,fun g hg =>
      (he' g hg).trans (he g hg)⟩

theorem dense (hc : G.Connected (B : Set (G.Point K))) : ∀ g ∈ B, g.eval z = 0 := by
  let := Algebra.FiniteType.isNoetherianRing K A
  let I := vanishIdeal (B : Set (G.Point K))
  let q := Ideal.Quotient.mk I
  let m := G.m.map q
  have hm : ∀ n : ℕ, q z ∈ m ^ n := by
    intro n
    obtain ⟨y,hy,he⟩ := h.order hz n
    rw [show m = _ from rfl,← Ideal.map_pow]
    apply (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mpr
    exact ⟨y,hy,Ideal.Quotient.eq.mpr fun g hg => by rw [map_sub,he _ hg,sub_self]⟩
  have ht : m ≠ ⊤ := by
    intro he
    obtain ⟨y,hy,hy'⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp
      (m.eq_top_iff_one.mp he)
    have h1 : y - 1 ∈ I := Ideal.Quotient.eq.mp (hy'.trans (map_one q).symm)
    have h2 : 1 ∈ G.m := by
      simpa only [sub_sub_cancel] using G.m.sub_mem hy (vanishIdeal_le B h1)
    exact one_ne_zero ((map_one G.ε).symm.trans ((G.mem_m _).mp h2))
  let _ : I.IsPrime := hc.prime
  exact Ideal.Quotient.eq_zero_iff_mem.mp (CharTwo.adic_separated m ht hm)

omit hz in
theorem subset (hc : G.Connected (B : Set (G.Point K))) {V : Set (G.Point K)}
    (hv : G.Closed V) (hs : S ⊆ V) : (B : Set (G.Point K)) ⊆ V := by
  intro g hg
  exact hv.test (fun _ hh => h.dense (fun x hx => hh _ (hs hx)) hc g hg)

end SubgroupDirections
end
end CharTwo.AffineGroup
