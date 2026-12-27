import CharTwo.VertexOrbitOpenQuotient

/-!
# Global functions by descent

We take all natural functions on the quotient, valued in the affine
line. Pullback to the group is injective and the image is exactly
the ring of right invariants for the subgroup scheme.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
variable {K A B S T : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

open AffineGroup
variable {G : AffineGroup K A} {C : G.SubgroupEquations} {P : Target K}

abbrev line (K : Type) [Field K] : Target K where
  obj S _ _ := S
  map f x := f x
  id _ := rfl
  comp _ _ _ := rfl
  descent := by
    intro S T _ _ _ _ u hu x h
    have hc : Compatible u (Polynomial.aeval (R := K) x) := by
      intro W _ _ a b he
      apply Polynomial.algHom_ext
      rw [AlgHom.comp_apply,AlgHom.comp_apply,Polynomial.aeval_X]
      exact h a b he
    obtain ⟨p,hp,_⟩ := hu.descend _ hc
    have he : u (p Polynomial.X) = x :=
      (DFunLike.congr_fun hp _).trans (Polynomial.aeval_X x)
    exact ⟨p Polynomial.X,he,fun y hy => hu.injective (hy.trans he.symm)⟩

structure TestRing (K : Type) [Field K] where
  ring : Type
  [comm : CommRing ring]
  [alg : Algebra K ring]

attribute [instance] TestRing.comm TestRing.alg

abbrev Family (P : Target K) := ∀ R : TestRing K, P.obj R.ring → R.ring

def atPoint (f : Family P) (x : P.obj S) : S := f (TestRing.mk S) x

def global (P : Target K) : Subalgebra K (Family P) where
  carrier := {z | ∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    (f : S →ₐ[K] T) (p : P.obj S), f (atPoint z p) = atPoint z (P.map f p)}
  algebraMap_mem' k := by intro S T _ _ _ _ f _; exact f.commutes k
  one_mem' := by intro S T _ _ _ _ f _; exact map_one f
  zero_mem' := by intro S T _ _ _ _ f _; exact map_zero f
  add_mem' {x y} hx hy S T _ _ _ _ f p := (map_add f (atPoint x p) (atPoint y p)).trans
    (congrArg₂ (· + ·) (hx f p) (hy f p))
  mul_mem' {x y} hx hy S T _ _ _ _ f p := (map_mul f (atPoint x p) (atPoint y p)).trans
    (congrArg₂ (· * ·) (hx f p) (hy f p))

def asLine (p : global P) : Morphism P (line K) where
  app x := atPoint p.val x
  nat f x := p.property f x

def asGlobal (p : Morphism P (line K)) : global P :=
  ⟨fun _ q => p.app q,fun f x => p.nat f x⟩

def pullGlobal (m : Morphism (groupFunctor G) P) : global P →ₐ[K] A where
  toFun p := atPoint p.val (m.app G.generic)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

variable {m : Morphism (groupFunctor G) P}

theorem pullGlobal_eval (p : global P) (g : G.Point S) :
    g.eval (pullGlobal m p) = atPoint p.val (m.app g) :=
  (p.property g.eval (m.app G.generic)).trans
    (congrArg (atPoint p.val) (m.nat g.eval G.generic))

theorem global_injective (h : Covered m) : Function.Injective (pullGlobal m) := by
  intro p q e
  have he : (asLine p).comp m = (asLine q).comp m := by
    apply Morphism.ext
    intro S _ _ g
    exact (pullGlobal_eval p g (m := m)).symm.trans
      ((congrArg g.eval e).trans (pullGlobal_eval q g))
  exact congrArg (fun φ => asGlobal φ) (h.epi he)

theorem global_range (h : Homogeneous C m) (a : A) :
    a ∈ (pullGlobal m).range ↔ C.incl.RightFixed a := by
  rw [AlgHom.mem_range]
  constructor
  · rintro ⟨p,rfl⟩ S _ _ g j
    rw [pullGlobal_eval,pullGlobal_eval,h.invariant g _ (by rw [←C.range];exact ⟨j,rfl⟩)]
  intro ha
  let φ : Morphism (groupFunctor G) (line K) :=
    { app := fun g => g.eval a, nat := fun _ _ => rfl }
  have hc : Invariant C φ := by
    intro S _ _ g j hj
    rw [←C.range] at hj
    obtain ⟨w,rfl⟩ := hj
    exact ha S g w
  obtain ⟨ψ,hψ,_⟩ := h.quotient hc
  exact ⟨asGlobal ψ,congrArg (fun r : Morphism (groupFunctor G) (line K) =>
    r.app G.generic) hψ⟩

end
end CharTwo.OrbitOpen
