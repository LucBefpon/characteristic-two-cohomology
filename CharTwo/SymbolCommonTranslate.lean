import CharTwo.SymbolParametrized

/-!
# Common points of parametrized subsets of connected subgroups

A dense parametrized subset of a connected subgroup meets every
translate by its elements. Consequently such a subset generates
the entire subgroup of rational points over an algebraically
closed field.
-/
namespace CharTwo.AffineGroup
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {S : Set (G.Point K)} {B : Subgroup (G.Point K)} {g : G.Point K}

theorem Parametrized.reduced (h : Parametrized S) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (_ : Algebra.FiniteType K R)
      (p : G.Point R), (∀ f : R →ₐ[K] K, Point.extend f p ∈ S) ∧
        ∀ a, p.eval a = 0 ↔ ∀ x ∈ S, x.eval a = 0 := by
  obtain ⟨R,hr,ar,fr,p,hp⟩ := h
  let q : R →ₐ[K] (R →ₐ[K] K) → K := AlgHom.pi id
  refine ⟨q.range,inferInstance,inferInstance,
    Algebra.FiniteType.of_surjective _ q.rangeRestrict_surjective,Point.extend q.rangeRestrict p,
    fun f => (hp _).mpr ⟨f.comp q.rangeRestrict,rfl⟩,fun a => ⟨?_,?_⟩⟩
  · intro he x hx
    obtain ⟨f,rfl⟩ := (hp x).mp hx
    exact congrFun (congrArg Subtype.val he) f
  · intro he
    exact Subtype.ext (funext fun f => he _ ((hp _).mpr ⟨f,rfl⟩))

theorem point_quotient_injective {R : Type} [CommRing R] [Algebra K R]
    (p : G.Point R) (I : Ideal A) (h : ∀ a, p.eval a = 0 ↔ a ∈ I) :
    ∃ f : (A ⧸ I) →ₐ[K] R, Function.Injective f ∧ ∀ a, f (Ideal.Quotient.mk I a) = p.eval a := by
  refine ⟨Ideal.Quotient.liftₐ I p.eval (fun a => (h a).mpr),?_,fun _ => rfl⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((h a).mp hx)

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem Parametrized.translate (h : Parametrized S) (hc : G.Connected (B : Set (G.Point K)))
    (hd : ∀ a : A, (∀ x ∈ S, x.eval a = 0) ↔ ∀ x ∈ B, x.eval a = 0)
    (hg : g ∈ B) : ∃ x ∈ S, ∃ y ∈ S, x = g*y := by
  obtain ⟨R,rR,aR,fR,p,hp,he⟩ := h.reduced
  let _ := Algebra.FiniteType.isNoetherianRing K A
  let I := vanishIdeal (B : Set (G.Point K))
  let _ : I.IsPrime := hc.prime
  let q := base R g * p
  have hq (a : A) : q.eval a = 0 ↔ a ∈ I := by
    have hq' : q.eval a = p.eval (G.regularL g⁻¹ a) := by
      change _ = (Point.extend p.eval ((base A g⁻¹)⁻¹ * G.generic)).eval a
      rw [map_mul,map_inv,extend_base,base_inv,inv_inv,extend_generic]
    have ht (x : G.Point K) : x.eval (G.regularL g⁻¹ a) = (g*x).eval a := by
      change G.regular (G.regularL g⁻¹ a) x = _
      rw [regular_left,inv_inv]
      rfl
    rw [hq',he,hd]
    constructor
    · intro hh x hx
      have h' := hh (g⁻¹*x) (B.mul_mem (B.inv_mem hg) hx)
      rwa [ht,mul_inv_cancel_left] at h'
    · intro ha x hx
      rw [ht]
      exact ha _ (B.mul_mem hg hx)
  obtain ⟨f,hf,hf'⟩ := point_quotient_injective p I fun a => (he a).trans (hd a)
  obtain ⟨k,hk,hk'⟩ := point_quotient_injective q I hq
  obtain ⟨u,v,huv⟩ := Vertex.common_point f k hf hk
  have hv : Point.extend u p = Point.extend v q := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    rw [Point.extend_eval,Point.extend_eval,← hf',← hk']
    exact DFunLike.congr_fun huv (Ideal.Quotient.mk I a)
  have he' : Point.extend v q = g * Point.extend v p := by
    rw [show q = _ from rfl,map_mul,extend_base]
    rfl
  exact ⟨_,hp u,_,hp v,hv.trans he'⟩

variable [CharP K 2]

theorem SubgroupDirections.translate (h : SubgroupDirections B S)
    (hc : G.Connected (B : Set (G.Point K))) (hp : Parametrized S) (hg : g ∈ B) :
    ∃ x ∈ S, ∃ y ∈ S, x = g*y :=
  hp.translate hc (fun _ => ⟨fun hz => h.dense hz hc,fun hz _ hx => hz _ (h.1 hx)⟩) hg

theorem SubgroupDirections.generate (h : SubgroupDirections B S)
    (hc : G.Connected (B : Set (G.Point K))) (hp : Parametrized S)
    {H : Subgroup (G.Point K)} (hh : S ⊆ (H : Set (G.Point K))) : B ≤ H := by
  intro g hg
  obtain ⟨x,hx,y,hy,rfl⟩ := h.translate hc hp hg
  exact (H.mul_mem_cancel_right (hh hy)).mp (hh hx)

end
end CharTwo.AffineGroup
