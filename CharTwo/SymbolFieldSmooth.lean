import CharTwo.SymbolFieldGraph

/-!
# Square-zero lifting for arbitrary field extensions

Over a perfect field of characteristic two, the maximal partially
lifted graph is defined on the entire extension field. This argument
uses no choice of a separating transcendence basis.
-/
namespace CharTwo.Symbol.FieldLift
noncomputable section
set_option autoImplicit false

variable {K L R S : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
  [CommRing S] [Algebra K S] {p : R →ₐ[K] S} {f : L →ₐ[K] S}
  {D : Subalgebra K (L × R)}

theorem Graph.maximal (h : Graph p f D) :
    ∃ E, Maximal (Graph p f) E := by
  let W := {B | Graph p f B}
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
    have hv {B} (hB : B ∈ c) : Graph p f B := hc hB
    refine ⟨E,⟨fun x b he => ⟨y,hy,(hv hy).square x b he⟩,?_,?_⟩,fun B hB _ hu => ⟨B,hB,hu⟩⟩
    · rintro z ⟨B,hB,hz⟩
      exact (hv hB).reduces z hz
    · rintro z ⟨B,hB,hz⟩
      exact (hv hB).separates z hz
  obtain ⟨E,_,hm⟩ := zorn_le_nonempty₀ W ub D h
  exact ⟨E,hm⟩

theorem graph_total (h : Maximal (Graph p f) D) (hp : Function.Surjective p)
    (x : L) : ∃ y : R, (x,y) ∈ D := by
  by_contra! hn
  obtain ⟨y,hy⟩ := hp (f x)
  let w := (x,y)
  have hw : w^2 ∈ D := h.1.square x y hy
  have hg := h.1.adjoin hp hw hy (by
    rintro ⟨u,v⟩ hv he
    change u = x at he
    exact hn v (he ▸ hv))
  exact hn y (h.2 hg (join_le hw) (mem_join hw))

theorem Graph.unique (h : Graph p f D) {x : L} {y z : R} (hy : (x,y) ∈ D)
    (hz : (x,z) ∈ D) : y = z :=
  sub_eq_zero.mp (h.separates _ (D.sub_mem hy hz) (sub_self x))

theorem lift [CharP K 2] (perfect : ∀ c : K, ∃ b, b^2 = c)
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

end
end CharTwo.Symbol.FieldLift
