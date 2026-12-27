import IndBGluing
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Data.Fintype.Option

/-!
Effective descent for finite affine covering families. The joint cover
hypothesis is on R → ∏ Sᵢ. Individual pieces need not be faithfully flat.
-/
noncomputable section
namespace IndB.Disjoint
open Presentation
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R S T U : Type} [Field K] [CommRing R] [Algebra K R]
  [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  [CommRing U] [Algebra K U] {P : Presentation K}

/-- One can assemble points and test equality after every pullback of
the family of component inclusions. -/
structure ProductTest (P : Presentation K) (ι : Type) : Prop where
  pack : ∀ (A : ι → Type) [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)]
    (p : ∀ i, P.Space (A i)), ∃ z : P.Space (∀ i, A i),
      ∀ i, z.res (Pi.evalAlgHom K A i) = p i
  test : ∀ (A : ι → Type) [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)]
    {W : Type} [CommRing W] [Algebra K W] (w : (∀ i, A i) →ₐ[K] W) (p q : P.Space W),
    (∀ {V : Type} [CommRing V] [Algebra K V] (u : W →ₐ[K] V) (i : ι) (v : A i →ₐ[K] V),
      u.comp w = v.comp (Pi.evalAlgHom K A i) → p.res u = q.res u) → p = q

private theorem carry (e : R ≃ₐ[K] S) {x : S →ₐ[K] T} {y : R →ₐ[K] T}
    (h : x.comp e.toAlgHom = y) : x = y.comp e.symm.toAlgHom := by
  rw [←h,AlgHom.comp_assoc]
  exact AlgHom.ext fun _ => (congrArg x (e.apply_symm_apply _)).symm

private theorem reindex {α β : Type} (e : α ≃ β) (h : ProductTest P α) :
    ProductTest P β where
  pack A _ _ p := by
    let B : α → Type := fun i => A (e i)
    let E := AlgEquiv.piCongrLeft K A e
    obtain ⟨z,hz⟩ := h.pack B (fun i => p (e i))
    refine ⟨z.res E.toAlgHom,?_⟩
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    have he : (Pi.evalAlgHom K A (e i)).comp E.toAlgHom = Pi.evalAlgHom K B i := by
      symm
      exact carry E.symm rfl
    rw [Space.res_comp,he,hz]
  test A _ _ W _ _ w p q hq := by
    let B : α → Type := fun i => A (e i)
    let E := AlgEquiv.piCongrLeft K A e
    apply h.test B (w.comp E.toAlgHom)
    intro V _ _ u i v hu
    apply hq u (e i) v
    exact carry (x := u.comp w) (y := v.comp (Pi.evalAlgHom K B i)) E hu

private def optionProd {α : Type} (K : Type) [Field K] (A : Option α → Type)
    [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)] :
    (∀ i, A i) ≃ₐ[K] A none × (∀ i, A (some i)) where
  __ := RingEquiv.piOptionEquivProd
  commutes' _ := rfl

private theorem step (H : Parts P) {α : Type} (h : ProductTest P α) :
    ProductTest P (Option α) where
  pack A _ _ p := by
    let B : α → Type := fun i => A (some i)
    let E := optionProd K A
    obtain ⟨z,hz⟩ := h.pack B (fun i => p (some i))
    obtain ⟨r,⟨h₁,h₂⟩,_⟩ := combine H (p none) z
    refine ⟨r.res E.symm.toAlgHom,?_⟩
    rintro (_ | i)
    · exact h₁
    exact (congrArg (fun s : P.Space (∀ i, B i) => s.res (Pi.evalAlgHom K B i)) h₂).trans (hz i)
  test A _ _ W _ _ w p q hq := by
    let B : α → Type := fun i => A (some i)
    let E := optionProd K A
    apply test_two H (w.comp E.symm.toAlgHom)
    · intro V _ _ u v hu
      exact hq u none v (carry (x := u.comp w) (y := v.comp (AlgHom.fst K (A none) (∀ i, B i))) E.symm hu)
    intro V _ _ u v hu
    apply h.test B v
    intro L _ _ l i b hb
    apply hq (l.comp u) (some i) b
    have he := carry (x := u.comp w) E.symm hu
    rw [AlgHom.comp_assoc,he,←AlgHom.comp_assoc,←AlgHom.comp_assoc,hb]
    rfl

theorem finite_products (H : Parts P) (ι : Type) [Finite ι] : ProductTest P ι := by
  refine Finite.induction_empty_option (P := ProductTest P) reindex ?_ (fun h => step H h) ι
  constructor
  · intro A _ _ p
    obtain ⟨z,_⟩ := empty H (∀ i, A i)
    exact ⟨z,fun i => i.elim⟩
  intro A _ _ W _ _ w p q _
  have : Subsingleton W := subsingleton_of_zero_eq_one
    ((map_zero w).symm.trans ((congrArg w (Subsingleton.elim 0 1)).trans (map_one w)))
  exact (empty H W).unique (y₁ := p) (y₂ := q) trivial trivial

variable {ι : Type} [Finite ι] {A : ι → Type}
  [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)]

theorem family (H : Parts P) (f : ∀ i, R →ₐ[K] A i) (hf : Cover (AlgHom.pi f))
    (p : ∀ i, P.Space (A i))
    (hp : ∀ {V : Type} [CommRing V] [Algebra K V] (i j : ι)
      (u : A i →ₐ[K] V) (v : A j →ₐ[K] V), u.comp (f i) = v.comp (f j) →
        (p i).res u = (p j).res v) :
    ∃! z : P.Space R, ∀ i, z.res (f i) = p i := by
  have H' := finite_products H ι
  obtain ⟨x,hx⟩ := H'.pack A p
  have m : ∀ {V : Type} [CommRing V] [Algebra K V] (u v : (∀ i, A i) →ₐ[K] V),
      u.comp (AlgHom.pi f) = v.comp (AlgHom.pi f) → x.res u = x.res v := by
    intro V _ _ u v e
    apply H'.test A u
    intro W _ _ l i a ha
    apply H'.test A (l.comp v)
    intro L _ _ r j b hb
    have he : (r.comp a).comp (f i) = b.comp (f j) := by
      apply AlgHom.ext
      intro t
      exact (congrArg r (DFunLike.congr_fun ha (AlgHom.pi f t))).symm.trans
        ((congrArg (r.comp l) (DFunLike.congr_fun e t)).trans
          (DFunLike.congr_fun hb (AlgHom.pi f t)))
    change (x.res (l.comp u)).res r = x.res (r.comp (l.comp v))
    rw [ha,hb,←Space.res_comp,←Space.res_comp,hx,hx]
    exact hp i j _ _ he
  obtain ⟨z,hz,_⟩ := Space.descend hf x m
  have hz' (i : ι) : z.res (f i) = p i :=
    (congrArg (fun s : P.Space (∀ i, A i) => s.res (Pi.evalAlgHom K A i)) hz).trans (hx i)
  refine ⟨z,hz',?_⟩
  intro t ht
  apply Space.res_injective hf
  apply H'.test A (AlgHom.id K (∀ i, A i))
  intro L _ _ l i a he
  rw [AlgHom.comp_id] at he
  rw [he]
  exact congrArg (fun s : P.Space (A i) => s.res a) ((ht i).trans (hz' i).symm)

#print axioms family
end IndB.Disjoint
