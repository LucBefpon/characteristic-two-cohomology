import PhaseTwo.ManuscriptBoundDataAdjoin

/-! # Corollary 10.3, lifting field maps over square-zero quotients -/
namespace PhaseTwo.ManuscriptBound
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace BorelLift

variable {K L R S : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
  [CommRing S] [Algebra K S] {p : R →ₐ[K] S} {f : L →ₐ[K] S}
  {D : Subalgebra K (L × R)} {q : ℕ}

/- The maximal-graph argument follows SymbolFieldSmooth. -/
theorem Graph.maximal (h : Graph q p f D) :
    ∃ E, Maximal (Graph q p f) E := by
  let W := {B | Graph q p f B}
  have ub : ∀ c ⊆ W, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ E ∈ W, ∀ z ∈ c, z ≤ E := by
    intro c hc hchain y hy
    let E : Subalgebra K (L × R) := {
      carrier := {u | ∃ C ∈ c, u ∈ C}
      one_mem' := ⟨y,hy,y.one_mem⟩
      zero_mem' := ⟨y,hy,y.zero_mem⟩
      algebraMap_mem' a := ⟨y,hy,y.algebraMap_mem a⟩
      add_mem' := by
        rintro a b ⟨C,hC,ha⟩ ⟨B,hB,hb⟩
        obtain ⟨P,hP,h₁,h₂⟩ := hchain.directedOn C hC B hB
        exact ⟨P,hP,P.add_mem (h₁ ha) (h₂ hb)⟩
      mul_mem' := by
        rintro a b ⟨C,hC,ha⟩ ⟨B,hB,hb⟩
        obtain ⟨P,hP,h₁,h₂⟩ := hchain.directedOn C hC B hB
        exact ⟨P,hP,P.mul_mem (h₁ ha) (h₂ hb)⟩ }
    have hv {B} (hB : B ∈ c) : Graph q p f B := hc hB
    refine ⟨E,⟨fun x b he => ⟨y,hy,(hv hy).powers x b he⟩,?_,?_⟩,fun B hB _ hu => ⟨B,hB,hu⟩⟩
    · rintro z ⟨B,hB,hz⟩
      exact (hv hB).reduces z hz
    · rintro z ⟨B,hB,hz⟩
      exact (hv hB).separates z hz
  obtain ⟨E,_,hm⟩ := zorn_le_nonempty₀ W ub D h
  exact ⟨E,hm⟩

theorem graph_total [Fact q.Prime] [CharP K q] (h : Maximal (Graph q p f) D) (hp : Function.Surjective p)
    (x : L) : ∃ y : R, (x,y) ∈ D := by
  by_contra! hn
  obtain ⟨y,hy⟩ := hp (f x)
  let w := (x,y)
  have hg := h.1.adjoin hp (w := w) hy (by
    rintro ⟨u,v⟩ hv he
    change u = x at he
    exact hn v (he ▸ hv))
  have hl : D ≤ Algebra.adjoin K (insert w (D : Set (L × R))) := fun z hz =>
    Algebra.subset_adjoin (Set.mem_insert_of_mem _ hz)
  exact hn y (h.2 hg hl (Algebra.subset_adjoin (Set.mem_insert _ _)))

theorem Graph.unique (h : Graph q p f D) {x : L} {y z : R} (hy : (x,y) ∈ D)
    (hz : (x,z) ∈ D) : y = z :=
  sub_eq_zero.mp (h.separates _ (D.sub_mem hy hz) (sub_self x))

theorem field_lift (q : ℕ) [Fact q.Prime] [CharP K q] (perfect : ∀ c : K, ∃ b, b^q = c)
    (hp : Function.Surjective p) (hz : ∀ x y : R, p x = 0 → p y = 0 → x*y = 0)
    (f : L →ₐ[K] S) : ∃ g : L →ₐ[K] R, p.comp g = f := by
  obtain ⟨_,h⟩ := initial perfect hz f
  obtain ⟨D,hm⟩ := h.maximal
  choose g hg using graph_total hm hp
  let q : L →ₐ[K] R := {
    toFun := g
    map_one' := hm.1.unique (hg 1) D.one_mem
    map_zero' := hm.1.unique (hg 0) D.zero_mem
    map_add' a b := hm.1.unique (hg _) (D.add_mem (hg a) (hg b))
    map_mul' a b := hm.1.unique (hg _) (D.mul_mem (hg a) (hg b))
    commutes' c := hm.1.unique (hg _) (D.algebraMap_mem c) }
  exact ⟨q,AlgHom.ext fun x => hm.1.reduces _ (hg x)⟩

end BorelLift

end
end PhaseTwo.ManuscriptBound
