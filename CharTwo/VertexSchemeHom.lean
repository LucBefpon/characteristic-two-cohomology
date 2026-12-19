import CharTwo.VertexSchemeWeight

/-!
# Extending regular homomorphisms to reduced subgroup schemes

If a homomorphism on a closed subgroup is given on coordinates by
regular functions, it induces a unique homomorphism of the affine
group schemes. Compatibility with products is a two-variable identity,
proved using density in both factors.
-/
namespace CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A B S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {D : AffineGroup K B}

theorem separating.product_ext (hd : G.separating) {s t : A ⊗[K] A}
    (h : ∀ x y : G.Point K, productMap x.eval y.eval s = productMap x.eval y.eval t) : s = t := by
  have step (x y : G.Point K) (z : A ⊗[K] A) :
      x.eval (Bar.FiniteGroup.slice y.eval.toLinearMap z) = productMap x.eval y.eval z := by
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [map_add,hz,hw]
    | tmul a b =>
      rw [Bar.FiniteGroup.slice_simple,map_smul,smul_eq_mul,productMap_apply_tmul]
      exact mul_comm (y.eval b) (x.eval a)
  exact hd.tensor fun y => hd fun x => (step x y s).trans ((h x y).trans (step x y t).symm)

def Hom.ofGround (hd : G.separating) (p : B →ₐ[K] A)
    (hp : ∀ x y : G.Point K, (⟨(x*y).eval.comp p⟩ : D.Point K) =
      (⟨x.eval.comp p⟩ : D.Point K) * ⟨y.eval.comp p⟩) : G.Hom D :=
  Hom.ofComul p fun b => by
    apply hd.product_ext
    intro x y
    rw [←Point.mul_eval]
    have e := congrArg (fun z : D.Point K => z.eval b) (hp x y)
    refine e.trans ?_
    rw [Point.mul_eval]
    generalize D.Δ b = t
    induction t using TensorProduct.inductionOn with
    | add t r ht hr => simp only [map_add,ht,hr]
    | tmul b c => rw [productMap_apply_tmul,Algebra.TensorProduct.map_tmul,productMap_apply_tmul]; rfl

theorem Hom.point_extend (f : G.Hom D) (x : G.Point S) :
    Point.extend x.eval (f.point G.generic) = f.point x := rfl

namespace Hull

variable {H J : Subgroup (G.Point K)}

def along (h : H ≤ J) : (scheme H).Hom (scheme J) where
  pull := Ideal.Quotient.liftₐ (ideal J) (π H) fun a ha =>
    (zero_iff H a).mpr (fun x hx => ha x (h hx))
  product := by
    intro R _ _ x y
    apply point_inj J
    rw [map_mul]
    exact map_mul (incl H).point x y

theorem incl_along (h : H ≤ J) (x : (scheme H).Point S) :
    (incl J).point ((along h).point x) = (incl H).point x := rfl

theorem along_injective (h : H ≤ J) : Function.Injective ((along h).point (R := S)) :=
  fun _ _ e => point_inj H (congrArg (incl J).point e)

theorem equality_of_members {a b : Coord H} (h : ∀ x : H,
    (member H x.property).eval a = (member H x.property).eval b) : a = b := by
  obtain ⟨a,rfl⟩ := onto H a
  obtain ⟨b,rfl⟩ := onto H b
  rw [←sub_eq_zero,←map_sub,zero_iff]
  intro x hx
  rw [map_sub,sub_eq_zero]
  exact h ⟨x,hx⟩

variable (f : H →* J)
    (reg : ∀ a : A, ∃ z : A, ∀ x : H, x.val.eval z = (f x).val.eval a)

include reg in
theorem regular_lift :
    ∃ p : A →ₐ[K] Coord H, ∀ (x : H) (a : A),
      (member H x.property).eval (p a) = (f x).val.eval a := by
  choose z hz using reg
  let v (a : A) := π H (z a)
  have e (x : H) (a : A) : (member H x.property).eval (v a) = (f x).val.eval a :=
    hz a x
  exact ⟨{
    toFun := v
    map_one' := equality_of_members fun x => by rw [e,map_one,map_one]
    map_mul' a b := equality_of_members fun x => by rw [e,map_mul,map_mul,e,e]
    map_zero' := equality_of_members fun x => by rw [e,map_zero,map_zero]
    map_add' a b := equality_of_members fun x => by rw [e,map_add,map_add,e,e]
    commutes' c := equality_of_members fun x => by rw [e,AlgHom.commutes,AlgHom.commutes]
    },e⟩


theorem hom_ext {P Q : (scheme H).Hom D} (h : ∀ x : H,
    P.point (member H x.property) = Q.point (member H x.property)) : P = Q := by
  have he : P.pull = Q.pull := AlgHom.ext fun a => equality_of_members fun x =>
    congrArg (fun t : D.Point K => t.eval a) (h x)
  cases P
  cases Q
  cases he
  rfl

include reg in
theorem regular_pull :
    ∃ q : Coord J →ₐ[K] Coord H, ∀ (x : H) (a : A),
      (member H x.property).eval (q (π J a)) = (f x).val.eval a := by
  obtain ⟨p,hp⟩ := regular_lift f reg
  have hz (a : A) (ha : a ∈ ideal J) : p a = 0 := by
    apply equality_of_members
    intro x
    rw [hp,map_zero]
    exact ha _ (f x).property
  exact ⟨Ideal.Quotient.liftₐ (ideal J) p hz,hp⟩

theorem regular_product_members
    (ψ : (scheme H).Point K → (scheme J).Point K)
    (he : ∀ x : H, (incl J).point (ψ (member H x.property)) = (f x).val)
    (x y : H) :
    ψ (member H x.property * member H y.property) =
      ψ (member H x.property) * ψ (member H y.property) := by
  have hm : member H x.property * member H y.property = member H (x*y).property := by
    apply point_inj H
    rw [map_mul,incl_member,incl_member,incl_member]
    rfl
  apply point_inj J
  rw [hm,he,map_mul (incl J).point,he,he,map_mul f]
  rfl

theorem regular_product (hc : G.Closed (H : Set (G.Point K)))
    (ψ : (scheme H).Point K → (scheme J).Point K)
    (he : ∀ x : H, (incl J).point (ψ (member H x.property)) = (f x).val)
    (g h : (scheme H).Point K) : ψ (g*h) = ψ g * ψ h := by
  obtain ⟨x,hx,rfl⟩ := member_onto H hc g
  obtain ⟨y,hy,rfl⟩ := member_onto H hc h
  exact regular_product_members f ψ he ⟨x,hx⟩ ⟨y,hy⟩

include reg in
theorem regular_map (hc : G.Closed (H : Set (G.Point K))) :
    ∃! F : (scheme H).Hom (scheme J), ∀ x : H,
      (incl J).point (F.point (member H x.property)) = (f x).val := by
  obtain ⟨q,hq⟩ := regular_pull f reg
  let ψ (x : (scheme H).Point K) : (scheme J).Point K := ⟨x.eval.comp q⟩
  have he (x : H) : (incl J).point (ψ (member H x.property)) = (f x).val :=
    Point.ext (AlgHom.ext (hq x))
  let F : (scheme H).Hom (scheme J) :=
    Hom.ofGround (separating H) q (regular_product f hc ψ he)
  have hs (x : H) : (incl J).point (F.point (member H x.property)) = (f x).val := he x
  exact ⟨F,hs,fun E hE => hom_ext fun x => point_inj J ((hE x).trans (hs x).symm)⟩

end Hull
end
end CharTwo.AffineGroup
