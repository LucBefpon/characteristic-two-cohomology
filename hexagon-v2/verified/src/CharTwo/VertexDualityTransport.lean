import CharTwo.VertexDualityPolynomial
import CharTwo.SymbolCanonicalInternal

/-!
# Transporting a normalization to a graded algebra model
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
open MvPolynomial
set_option autoImplicit false
variable {K R ι : Type} [Field K] [CommRing R] [Algebra K R]
    {σ B : Type} {d : ℕ} {w : B → ℕ} {r : σ → R} {g : B → R}
    {W : IndexedAlgebra K R ℤ}
    {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {Y : G.AlgebraAction R} (h : Graded W Y) (hd : G.separating)
    (hy : CentralTrivial Y)
    (hc : CharacterFree G) {D : ℕ}
    {S : Type} [CommRing S] [Algebra K S] {V : IndexedAlgebra K S ℤ}
    (u : GradingEquiv W V)

open Vertex.Free

theorem word_map :
    word (u.e ∘ r) (u.e ∘ g) = u.e.toLinearEquiv.toLinearMap ∘ word r g := by
  funext i
  change _ = u.e (word r g i)
  simp only [word,Function.comp_apply,Finsupp.prod,map_mul,map_prod,map_pow]

include u in
theorem Normalization.transport (F : Normalization W D) : Normalization V D := by
  obtain ⟨d,σ,B,hσ,hB,w,r,g,b,τ,F,hd,he,ht⟩ := F
  refine ⟨d,σ,B,hσ,hB,w,u.e ∘ r,u.e ∘ g,b,τ,
    ⟨F.pos,F.bound,fun i => (u.mem _ _).mpr (F.parameter i),
      fun i => (u.mem _ _).mpr (F.generator i),?_,?_⟩,hd,he,ht⟩
  · rw [word_map]
    exact F.independent.map' _ (LinearMap.ker_eq_bot.mpr u.e.injective)
  rw [word_map,Set.range_comp,←Submodule.map_span,F.spanning,Submodule.map_top,LinearEquiv.range]

include hy in
theorem transport_central {Z : G.AlgebraAction S}
    (he : Y.Equivariant Z u.e.toAlgHom) : CentralTrivial Z := by
  intro k hk a
  obtain ⟨x,rfl⟩ := u.e.surjective a
  have eq : Z.act k (u.e x) = u.e (Y.act k x) :=
    AffineGroup.AlgebraAction.Equivariant.on_act he k x
  rw [eq,hy k hk]

end
end CharTwo.Canonical.Ambient
