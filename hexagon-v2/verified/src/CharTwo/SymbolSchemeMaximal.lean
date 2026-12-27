import CharTwo.SymbolSchemeTorus

/-!
# Containment and maximality of embedded split tori

Maximality compares the subgroup functors of all embedded split tori,
allowing arbitrary ranks and parametrizations. Containment of a split
torus in an arbitrary closed subgroup can be tested on ground points
even when the ambient closed subgroup is nonreduced.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {r l : ℕ} {f : G.SplitMap r} {g : G.SplitMap l}

theorem SubgroupEquations.hull_le (U : G.SubgroupEquations) {H : Subgroup (G.Point K)}
    (h : H ≤ U.points K) (S : Type) [CommRing S] [Algebra K S] :
    ((Hull.incl H).point (R := S)).range ≤ U.points S := by
  intro x hx
  apply (U.test S x).mpr
  intro a ha
  apply (Hull.points _ x).mp hx
  intro y hy
  exact (U.test _ _).mp (h hy) ha

namespace SplitMap

def Contained (f : G.SplitMap r) (g : G.SplitMap l) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra K S], (f.hom S).range ≤ (g.hom S).range

def Maximal (f : G.SplitMap r) : Prop :=
  ∀ {l : ℕ} (g : G.SplitMap l), g.ClosedImmersion → f.Contained g →
    ∀ (S : Type) [CommRing S] [Algebra K S], (g.hom S).range = (f.hom S).range

namespace ClosedImmersion
variable [Infinite K] (hf : f.ClosedImmersion)
include hf

theorem contained_iff (U : G.SubgroupEquations) :
    (∀ (S : Type) [CommRing S] [Algebra K S], (f.hom S).range ≤ U.points S) ↔
      (f.hom K).range ≤ U.points K := by
  refine ⟨fun h => h K,fun h S _ _ => ?_⟩
  rw [hf.range]
  exact U.hull_le h S

theorem le_iff (hg : g.ClosedImmersion) :
    f.Contained g ↔ (f.hom K).range ≤ (g.hom K).range :=
  hf.contained_iff hg.equations

theorem eq_iff (hg : g.ClosedImmersion) :
    (∀ (S : Type) [CommRing S] [Algebra K S], (f.hom S).range = (g.hom S).range) ↔
      (f.hom K).range = (g.hom K).range := by
  refine ⟨fun h => h K,fun h S _ _ => ?_⟩
  exact le_antisymm ((hf.le_iff hg).mpr h.le S) ((hg.le_iff hf).mpr h.ge S)

theorem maximal_iff : f.Maximal ↔ hf.torus.Maximal := by
  constructor
  · intro h n T hT
    have hle : (f.hom K).range ≤ (T.splitMap.hom K).range := by
      rw [T.splitMap_ground]
      exact hT
    have he := h T.splitMap T.splitMap_closed ((hf.le_iff T.splitMap_closed).mpr hle) K
    rw [T.splitMap_ground] at he
    exact he
  intro h n g hg hle
  apply (hg.eq_iff hf).mpr
  exact h hg.torus (hle K)

end ClosedImmersion
end SplitMap

theorem Torus.splitMap_maximal [Infinite K] (T : G.Torus r) :
    T.splitMap.Maximal ↔ T.Maximal := by
  rw [T.splitMap_closed.maximal_iff,T.recover_chart]

end
end CharTwo.AffineGroup
