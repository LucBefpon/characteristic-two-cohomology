import CharTwo.SymbolSchemeFlags
import CharTwo.VertexSchemeFlags

/-!
# Weights, highest vectors and induced sections in the input charts

The torus is used via its originally given maps. The tests for highest
vectors and induced sections use the supplied affine subgroup schemes,
so presentations with different coordinate rings are allowed.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
variable {K A B C M : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C] [AddCommGroup M] [Module K M]
    {G : AffineGroup K A} {D : AffineGroup K B} {F : G.Flag} {j : D.Hom G}

theorem NaturalCharacter.ext {χ ψ : D.NaturalCharacter} (h :
    ∀ (S : Type) [CommRing S] [Algebra K S] (x : D.Point S), χ.hom S x = ψ.hom S x) : χ = ψ := by
  have e : χ.hom = ψ.hom := funext fun S => funext fun _ => funext fun _ => MonoidHom.ext (h S)
  cases χ
  cases ψ
  cases e
  rfl

def Hom.ExtendsCharacter {r : ℕ} (j : D.Hom G) (f : G.SplitMap r) (a : Lattice r)
    (χ : D.NaturalCharacter) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra K S] (x : D.Point S) (t : Fin r → Sˣ),
    j.point x = f.hom S t → χ.hom S x = ∏ i, t i ^ a i

theorem Flag.Data.weight_input [Infinite K] (d : F.Data) {f : G.SplitMap F.rank}
    (hf : F.T.splitMap = f) (V : G.Representation M) (a : F.P) (x : M) :
    x ∈ d.weight V a ↔ ∀ (S : Type) [CommRing S] [Algebra K S] (t : Fin F.rank → Sˣ),
      V.onTest S (f.hom S t) (1 ⊗ₜ[K] x) = ((∏ i, t i ^ a i : Sˣ) : S) ⊗ₜ[K] x := by
  rw [←hf]
  exact d.weight_laurent V a x

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem Hom.SchemeBorel.identify {H : Subgroup (G.Point K)}
    (hj : j.SchemeBorel) (hp : (j.point (R := K)).range = H) :
    ∃ (u : D.Hom (Hull.scheme H)) (v : (Hull.scheme H).Hom D),
      (∀ (S : Type) [CommRing S] [Algebra K S] (x : D.Point S),
        (Hull.incl H).point (u.point x) = j.point x) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (b : (Hull.scheme H).Point S),
        j.point (v.point b) = (Hull.incl H).point b := by
  subst H
  obtain ⟨u,v,hu,hv,_⟩ := hj.identified
  exact ⟨u,v,fun _ _ _ x => congrArg (fun w => Hom.point w x) hu,
    fun _ _ _ b => congrArg (fun w => Hom.point w b) hv⟩

namespace Flag.Data
variable [CharP K 2] (d : F.Data) (red : G.Reductive) {f : G.SplitMap F.rank}
  (hf : F.T.splitMap = f) (hj : j.SchemeBorel)

include d hj red in
theorem upper_input (hp : (j.point (R := K)).range = F.plus) (X : G.AlgebraAction C) (x : C) :
    x ∈ X.upperFixed F ↔ ∀ (S : Type) [CommRing S] [Algebra K S]
      (p : C →ₐ[K] S) (b : D.Point S), (∀ χ : D.NaturalCharacter, χ.hom S b = 1) →
        X.point p (j.point b) x = p x := by
  obtain ⟨u,v,hu,hv⟩ := hj.identify hp
  rw [d.upper_common_kernel red]
  constructor
  · intro h S _ _ p b hb
    rw [←hu]
    exact h S p _ fun χ => hb (χ.pullback u)
  intro h S _ _ p b hb
  rw [←hv]
  exact h S p _ fun χ => hb (χ.pullback v)

variable (hp : (j.point (R := K)).range = F.minus)

include red hf hj hp d

theorem character_input (a : F.P) :
    ∃! χ : D.NaturalCharacter, j.ExtendsCharacter f a χ := by
  obtain ⟨u,v,hu,hv⟩ := hj.identify hp
  let θ := (d.borelCharacter_groupLike red a).functorial
  refine ⟨θ.pullback u,?_,?_⟩
  · intro S _ _ x t e
    let b := (F.T.chartEquiv S).symm t
    have he : u.point x = (Torus.torusInto (d.halves red).2).point b := by
      apply Hull.point_inj F.minus
      rw [hu,e,Torus.torusInto_incl,←hf]
      rfl
    change (d.borelCharacter_groupLike red a).character S (u.point x) = _
    rw [he,d.borelCharacter_laurent,Torus.schemeProjection_torus]
    exact congrArg (fun t => ∏ i, t i ^ a i) ((F.T.chartEquiv S).apply_symm_apply t)
  intro χ hχ
  apply NaturalCharacter.ext
  intro S _ _ x
  have e : v.point (u.point x) = x := hj.closed.injective (by rw [hv,hu])
  refine (congrArg (χ.hom S) e).symm.trans
    (d.borelCharacter_unique red a (χ.pullback v) ?_ (u.point x))
  intro R _ _ t
  apply hχ R
  rw [hv,Torus.torusInto_incl,←hf]
  exact congrArg (Hull.incl F.T.τ.range).point ((F.T.chartEquiv R).symm_apply_apply t).symm

theorem nabla_input (a : F.P) (χ : D.NaturalCharacter) (hχ : j.ExtendsCharacter f a χ) (z : A) :
    G.regular z ∈ d.nabla a ↔ ∀ (S : Type) [CommRing S] [Algebra K S]
      (g : G.Point S) (b : D.Point S),
      (g * (j.point b)⁻¹).eval z = (χ.hom S b : S) * g.eval z := by
  obtain ⟨u,v,hu,hv⟩ := hj.identify hp
  have he (S : Type) [CommRing S] [Algebra K S] (b : (Hull.scheme F.minus).Point S) :
      χ.hom S (v.point b) = (d.borelCharacter_groupLike red a).character S b := by
    apply d.borelCharacter_unique red a (χ.pullback v)
    intro R _ _ t
    apply hχ R
    rw [hv,Torus.torusInto_incl,←hf]
    exact congrArg (Hull.incl F.T.τ.range).point ((F.T.chartEquiv R).symm_apply_apply t).symm
  rw [d.nabla_scheme red a]
  constructor
  · intro h S _ _ g b
    have e : v.point (u.point b) = b := hj.closed.injective (by rw [hv,hu])
    have hh := h S g (u.point b)
    rwa [hu,←he,e] at hh
  intro h S _ _ g b
  rw [←he,←hv]
  exact h S g (v.point b)

end Flag.Data
end
end CharTwo.AffineGroup
