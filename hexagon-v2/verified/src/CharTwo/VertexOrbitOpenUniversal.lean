import CharTwo.VertexOrbitOpenTarget

/-!
# Effective quotients by fppf descent

A natural transformation admitting affine fppf pullbacks represents
the quotient by its equivalence relation. We use the pullback universal
property to construct a unique descended value over each affine test
point and prove naturality including for nonflat changes of test ring.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

variable {P Q R : Target K} {m : Morphism P Q} {φ : Morphism P R}

def Evaluates (m : Morphism P Q) (φ : Morphism P R) (q : Q.obj S) (r : R.obj S) : Prop :=
  ∀ {W : Type} [CommRing W] [Algebra K W] (l : S →ₐ[K] W) (x : P.obj W),
    Q.map l q = m.app x → R.map l r = φ.app x

theorem Covered.evaluates (h : Covered m) (c : Constant m φ) (q : Q.obj S) :
    ∃! r : R.obj S, Evaluates m φ q r := by
  obtain ⟨T,_,_,u,x,hu,hx,hc⟩ := h q
  have d : ∀ {W : Type} [CommRing W] [Algebra K W] (a b : T →ₐ[K] W),
      a.comp u = b.comp u → R.map a (φ.app x) = R.map b (φ.app x) := by
    intro W _ _ a b he
    rw [φ.nat,φ.nat]
    apply c
    rw [←m.nat,←m.nat,←hx,←Q.comp,←Q.comp,he]
  obtain ⟨r,hr,hr'⟩ := R.descent u hu (φ.app x) d
  refine ⟨r,?_,fun z hz => hr' z (hz u x hx)⟩
  intro W _ _ l z he
  obtain ⟨f,⟨hf,he'⟩,_⟩ := hc l z he
  rw [←hf,R.comp,hr,φ.nat,he']

theorem Evaluates.nat {q : Q.obj S} {r : R.obj S} (h : Evaluates m φ q r)
    (v : S →ₐ[K] T) : Evaluates m φ (Q.map v q) (R.map v r) := by
  intro W _ _ l x he
  rw [←R.comp]
  exact h _ x (by rw [Q.comp];exact he)

theorem Evaluates.of_comp {ψ : Morphism Q R} (he : ψ.comp m = φ) (q : Q.obj S) :
    Evaluates m φ q (ψ.app q) := by
  intro W _ _ l x hx
  rw [ψ.nat,hx,←he]
  rfl

theorem Covered.quotient (h : Covered m) (c : Constant m φ) :
    ∃! ψ : Morphism Q R, ψ.comp m = φ := by
  let ψ : Morphism Q R := {
    app := fun q => (h.evaluates c q).choose
    nat := fun v q => (h.evaluates c (Q.map v q)).choose_spec.2 _
      (Evaluates.nat (h.evaluates c q).choose_spec.1 v) }
  have hψ {U : Type} [CommRing U] [Algebra K U] (q : Q.obj U) : Evaluates m φ q (ψ.app q) :=
    (h.evaluates c q).choose_spec.1
  refine ⟨ψ,Morphism.ext ?_,fun f hf => Morphism.ext ?_⟩
  · intro S _ _ x
    exact (R.id _).symm.trans (hψ (m.app x) (AlgHom.id K S) x (Q.id _))
  intro S _ _ q
  exact (h.evaluates c q).unique (Evaluates.of_comp hf q) (hψ q)

theorem Covered.epi (h : Covered m) {ψ ψ' : Morphism Q R} (he : ψ.comp m = ψ'.comp m) :
    ψ = ψ' := by
  have c : Constant m (ψ'.comp m) := fun x y e => congrArg (fun z => ψ'.app z) e
  exact (h.quotient c).unique he rfl

theorem Covered.descends_iff (h : Covered m) :
    (∃! ψ : Morphism Q R, ψ.comp m = φ) ↔ Constant m φ := by
  refine ⟨?_,h.quotient⟩
  rintro ⟨ψ,rfl,_⟩
  exact fun x y e => congrArg (fun z => ψ.app z) e

end
end CharTwo.OrbitOpen
