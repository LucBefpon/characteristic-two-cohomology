import CharTwo.YonedaRealization

/-!
# The sequence-level meaning of the symbol comparison

The multiplication here is composition, pullback, pushout or splicing
according to the two degrees. Representatives are compared by the usual
zigzag relation on extensions. The addition test uses the Baer sum.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false
open Bar.Yoneda Bar.Yoneda.Extension Symbol Frontier.Tate

variable {K A B : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  [CommRing B] [Algebra K B] [Algebra.FiniteType K B] {G : AffineGroup K A} {J : AffineGroup K B}
  {p q : ℕ}
attribute [local instance] finite_first finite_dist

structure SequenceSymbols (G : AffineGroup K A) (s : G.Smooth) : Prop where
  of_sequence : ∀ {q} (x : Extension G.aug q), ∃ (a : fixedRing G.σ.toRingHom)
    (ha : a.val ∈ G.m ^ q), G.ExtensionSymbol s x a ha
  of_function : ∀ {q} (a : fixedRing G.σ.toRingHom) (ha : a.val ∈ G.m ^ q),
    ∃ x : Extension G.aug q, G.ExtensionSymbol s x a ha
  relation : ∀ {q} {x y : Extension G.aug q} {a b : fixedRing G.σ.toRingHom}
    {ha : a.val ∈ G.m ^ q} {hb : b.val ∈ G.m ^ q},
    G.ExtensionSymbol s x a ha → G.ExtensionSymbol s y b hb →
      (x.Same y ↔ ∃ c : A, a.val - b.val + (c + G.σ c) ∈ G.m ^ (q+1))
  product : ∀ {p q} {x : Extension G.aug p} {y : Extension G.aug q}
    {a b : fixedRing G.σ.toRingHom} {ha : a.val ∈ G.m ^ p} {hb : b.val ∈ G.m ^ q},
    G.ExtensionSymbol s x a ha → G.ExtensionSymbol s y b hb →
      G.ExtensionSymbol s (x.product y) (a*b) (mul_pow_mem ha hb)
  addition : ∀ {q} {x y : Self G.aug q} {a b : fixedRing G.σ.toRingHom}
    {ha : a.val ∈ G.m ^ (q+1)} {hb : b.val ∈ G.m ^ (q+1)},
    G.ExtensionSymbol s (positive x) a ha → G.ExtensionSymbol s (positive y) b hb →
      G.ExtensionSymbol s (positive (x.baer y)) (a+b) ((G.m ^ (q+1)).add_mem ha hb)

theorem Reductive.sequenceSymbols (h : G.Reductive) : G.SequenceSymbols h.smooth :=
  ⟨fun x => h.extension_has_symbol x,fun a => h.symbol_has_extension a,
    fun x y => same_iff_transfer (h := h) x y,fun x y => product_symbol (h := h) x y,
    fun x y => sum_symbol (h := h) x y⟩

end
end CharTwo.AffineGroup

#print axioms CharTwo.AffineGroup.Reductive.sequenceSymbols
