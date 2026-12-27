import CharTwo.SymbolBorelTransport

/-!
# Density on the positive Borel

The nonzero adjoint weights in the Lie algebra of the positive Borel
are exactly the specified positive roots. The corresponding parameter
lines and torus lines generate all its tangent directions. Density of
the product of the torus and the unipotent elements follows.
-/
namespace CharTwo.AffineGroup
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {B : Subgroup (G.Point K)} {r : ℕ} {F : G.Flag} {d : F.Data}

def curveDirections (S : Set (G.Point K)) (h : 1 ∈ S)
    (mul : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S) : AddSubmonoid G.lie where
  carrier := {v | Along S v}
  zero_mem' := Along.zero h
  add_mem' hx hy := hx.add hy mul

variable [CharP K 2] [Infinite K] [Algebra.FiniteType K A]

theorem Torus.ad_expansion_subgroup (T : G.Torus r) (ht : T.τ.range ≤ B) {x : G.lie}
    (hx : x ∈ subgroupLie B) :
    ∃ (S : Finset (Lattice r)) (v : Lattice r → G.lie),
      (∀ i ∈ S, T.Weight i (v i) ∧ v i ≠ 0 ∧ v i ∈ subgroupLie B) ∧ ∑ i ∈ S, v i = x := by
  obtain ⟨S,v,hw,he⟩ := T.ad_expansion x
  refine ⟨S,v,fun i hi => ⟨(hw i hi).1,(hw i hi).2,?_⟩,he⟩
  intro a ha
  apply coefficient_zero (K := K) S (fun j => G.jetCovector a (v j)) _ i hi
  intro t
  rw [show ∑ j ∈ S, (character j t : K) • G.jetCovector a (v j) =
    G.jetCovector a (localAd (T.τ t) x) by
      rw [← he,map_sum,map_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [(hw j hj).1 t,map_smul]]
  exact subgroupLie_ad hx (ht ⟨t,rfl⟩) a ha

namespace Flag

def productPlus (F : G.Flag) : Set (G.Point K) :=
  {g | ∃ t ∈ F.T.τ.range, ∃ u ∈ F.U, t*u = g}

omit [CharP K 2] [Infinite K] [Algebra.FiniteType K A] in
theorem torus_product {t : G.Point K} (ht : t ∈ F.T.τ.range) : t ∈ F.productPlus :=
  ⟨t,ht,1,unipotents_one F.plus,mul_one _⟩

omit [CharP K 2] [Infinite K] [Algebra.FiniteType K A] in
theorem upper_product {u : G.Point K} (hu : u ∈ F.U) : u ∈ F.productPlus :=
  ⟨1,F.T.τ.range.one_mem,u,hu,one_mul _⟩

namespace Data.RootGroups.RootSpaces
variable {p : d.RootGroups} (h : p.RootSpaces) (hc : F.T.SelfCentralizing)
include h

theorem product_mul (x : G.Point K) (hx : x ∈ F.productPlus)
    (y : G.Point K) (hy : y ∈ F.productPlus) : x*y ∈ F.productPlus := by
  obtain ⟨t,ht,u,hu,rfl⟩ := hx
  obtain ⟨s,hs,v,hv,rfl⟩ := hy
  exact ⟨t*s,F.T.τ.range.mul_mem ht hs,_,h.upper_mul _ (F.normalize hs hu) _ hv,
    by simp only [mul_assoc,mul_inv_cancel_left]⟩

include hc

theorem product_directions : SubgroupDirections F.plus F.productPlus := by
  constructor
  · rintro _ ⟨t,ht,u,hu,rfl⟩
    exact F.plus.mul_mem (F.torus_plus ht) hu.1
  intro v hv
  obtain ⟨S,w,hw,he⟩ := F.T.ad_expansion_subgroup F.torus_plus hv
  rw [← he]
  apply (curveDirections F.productPlus (torus_product F.T.τ.range.one_mem) h.product_mul).sum_mem
  intro i hi
  obtain ⟨h₀,h₁,h₂⟩ := hw i hi
  by_cases hn : i = 0
  · subst i
    exact ⟨_,F.T.line_velocity (hc _ h₀),fun _ => torus_product ⟨_,rfl⟩⟩
  have ha : i ∈ d.roots := (d.positive _).mpr ⟨hn,w i,h₂,h₁,h₀⟩
  obtain ⟨c,hc'⟩ := h.plus i ha (w i) h₀
  rw [hc']
  exact ⟨_,HasVelocity.parameter (p.root i ha).plus c,
    fun _ => upper_product ((p.root i ha).positive _)⟩

theorem product_dense {a : A} (ha : ∀ t ∈ F.T.τ.range, ∀ u ∈ F.U, (t*u).eval a = 0) :
    ∀ g ∈ F.plus, g.eval a = 0 := by
  apply (h.product_directions hc).dense _ F.positive.1.2.1
  rintro _ ⟨t,ht,u,hu,rfl⟩
  exact ha t ht u hu

theorem conjugates : ∀ g, g ∈ F.plus ↔ p.n⁻¹*g*p.n ∈ F.minus := by
  let C := F.minus.comap (conjugate p.n).point
  have he : ∀ g, g ∈ C ↔ p.n⁻¹*g*p.n ∈ F.minus := fun g => by
    change (conjugate p.n).point g ∈ F.minus ↔ _
    rw [conjugate_at]
  have hs : G.SolvableConnected C := F.negative.1.conjugated _
  have hl : F.plus ≤ C := by
    apply (h.product_directions hc).subset F.positive.1.2.1 hs.1
    rintro _ ⟨t,ht,u,hu,rfl⟩
    apply C.mul_mem
    · apply (he t).mpr
      obtain ⟨w,rfl⟩ := MonoidHom.mem_range.mp ht
      obtain ⟨v,hv,_⟩ := p.implements w
      exact F.torus_minus ⟨v,hv.symm⟩
    · exact (he _).mpr (h.upper hu).1
  have hh := F.positive.2 C hs hl
  intro g
  rw [← he,hh]

end Data.RootGroups.RootSpaces
end Flag
end
end CharTwo.AffineGroup
