import PhaseTwo.OrbitFieldGradedLocalFiber

/-! # Realizing any graded isomorphism at regular marks by a common étale chart -/
namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}

open Module
variable {q : A →ₐ[K] K} {p : B →ₐ[K] K}
    {T C : Type} [CommRing T] [Algebra K T] [CommRing C] [Algebra K C]
    {t : T →ₐ[K] K} {c : C →ₐ[K] K}
    {a : T →ₐ[K] A} {b : T →ₐ[K] B} {l : A →ₐ[K] C} {r : B →ₐ[K] C}

theorem first_commutes (ha : q.comp a = t) (hb : p.comp b = t)
    (hl : c.comp l = q) (hr : c.comp r = p) (h : l.comp a = r.comp b)
    (x : piece K (RingHom.ker t) 1) :
    firstArrow hl (firstArrow ha x) = firstArrow hr (firstArrow hb x) := by
  obtain ⟨x,hx⟩ := x
  obtain ⟨y,hy,rfl⟩ := mem_piece.mp hx
  apply Subtype.ext
  change gradedArrow hl (gradedArrow ha (term _ _ y hy)) = gradedArrow hr (gradedArrow hb (term _ _ y hy))
  rw [gradedArrow_term,gradedArrow_term,gradedArrow_term,gradedArrow_term,term_eq_iff]
  have he : l (a y) = r (b y) := DFunLike.congr_fun h y
  rw [he,sub_self]
  exact Ideal.zero_mem _

def Realized (s : Tangent (RingHom.ker q) ≃ₐ[K] Tangent (RingHom.ker p)) : Prop :=
  ∃ (D : Type) (_ : CommRing D) (_ : Algebra K D) (_ : Algebra.FiniteType K D)
    (w : D →ₐ[K] K) (f : A →ₐ[K] D) (g : B →ₐ[K] D)
    (hf : w.comp f = q) (hg : w.comp g = p),
      JetAt f w ∧ JetAt g w ∧ ∀ x, gradedArrow hf x = gradedArrow hg (s x)

variable {s : Tangent (RingHom.ker q) ≃ₐ[K] Tangent (RingHom.ker p)}

theorem Realized.localIso (h : Realized s) : LocalIso q p := by
  obtain ⟨D,_,_,_,w,f,g,hf,hg,hj,hj',_⟩ := h
  exact ⟨D,_,_,inferInstance,w,f,g,hf,hg,hj,hj'⟩

theorem realized_of_basis (hs : Cone.Preserves s.toAlgHom)
    (e : piece K (RingHom.ker q) 1 ≃ₗ[K] piece K (RingHom.ker p) 1)
    (he : ∀ x : piece K (RingHom.ker q) 1, s x.val = (e x).val)
    {d : ℕ} (z : Basis (Fin d) K (piece K (RingHom.ker q) 1))
    [Algebra.FiniteType K A] [Algebra.FiniteType K B] (hq : Regular q) (hp : Regular p) :
    Realized s := by
  obtain ⟨f,hf,jf,bf⟩ := regular_parameters q z hq
  obtain ⟨g,hg,jg,bg⟩ := regular_parameters p (z.map e) hp
  obtain ⟨D,_,_,_,u,v,huv⟩ := glue_exists f g
  obtain ⟨w,⟨hu,hv⟩,_⟩ := huv.2 q p (hf.trans hg.symm)
  have hl : firstArrow hu = (firstArrow hv).comp e.toLinearMap := by
    apply z.ext
    intro i
    change firstArrow hu (z i) = firstArrow hv ((z.map e) i)
    rw [← bf,← bg]
    exact first_commutes hf hg hu hv huv.1 _
  refine ⟨D,_,_,inferInstance,w,u,v,hu,hv,huv.left w (by rwa [hv]),huv.swap.left w (by rwa [hu]),?_⟩
  have h : gradedArrow hu = (gradedArrow hv).comp s.toAlgHom := by
    apply ext_linear
    intro x hx
    have ha : s x ∈ piece K (RingHom.ker p) 1 := hs hx
    have hz : (⟨s x,ha⟩ : piece K (RingHom.ker p) 1) = e ⟨x,hx⟩ := Subtype.ext (he ⟨x,hx⟩)
    change (firstArrow hu ⟨x,hx⟩).val = (firstArrow hv ⟨s x,ha⟩).val
    rw [hl,hz]
    rfl
  exact fun x => DFunLike.congr_fun h x

theorem regular_realized [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (hq : Regular q) (hp : Regular p) (hs : Cone.Preserves s.toAlgHom) : Realized s := by
  let := (point_rational q).finite_piece 1
  let v : piece K (RingHom.ker q) 1 →ₗ[K] piece K (RingHom.ker p) 1 :=
    s.toLinearMap.restrict (fun _ hx => hs hx)
  have hv : Function.Bijective v := by
    constructor
    · exact fun _ _ he => Subtype.ext (s.injective (congrArg Subtype.val he))
    rintro ⟨y,hy⟩
    obtain ⟨x,hx,hxy⟩ := hs.onto s.surjective hy
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  exact realized_of_basis hs (LinearEquiv.ofBijective v hv) (fun _ => rfl)
    (finBasis K _) hq hp

end
end PhaseTwo.OrbitFieldGradedLocal
