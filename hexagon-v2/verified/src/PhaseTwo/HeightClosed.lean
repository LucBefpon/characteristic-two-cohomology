import PhaseTwo.HeightScalar

/-! # Agreement with the original height bound over an algebraically closed field -/
namespace PhaseTwo.HeightField
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Geometric
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K A R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
  {G : AffineGroup K A} {X : G.AlgebraAction R}

def unitHom (G : AffineGroup K A) : G.Hom (G.extendField K) where
  pull := (Algebra.TensorProduct.lid K A).toAlgHom
  product := by
    intro S _ _ x y
    let t (z : G.Point S) : (G.extendField K).Point S :=
      ⟨z.eval.comp (Algebra.TensorProduct.lid K A).toAlgHom⟩
    have ht (z : G.Point S) : G.restrictPoint K S (t z) = z := by
      apply Point.ext
      apply AlgHom.ext
      intro a
      change z.eval (Algebra.TensorProduct.lid K A ((1 : K) ⊗ₜ[K] a)) = _
      rw [Algebra.TensorProduct.lid_tmul,one_smul]
    change t (x*y) = t x * t y
    apply (G.restrictPoint K S).injective
    rw [map_mul,ht,ht,ht]

def unitIso (G : AffineGroup K A) : G.Isomorphism (G.extendField K) where
  hom := unitHom G
  inv := { pull := includeRight, product := fun {S} _ _ x y => map_mul (G.restrictPoint K S) x y }
  left := by
    apply Hom.ext
    apply AlgHom.ext
    intro a
    exact (Algebra.TensorProduct.lid K A).apply_symm_apply a
  right := by
    apply Hom.ext
    apply AlgHom.ext
    intro a
    exact (Algebra.TensorProduct.lid K A).symm_apply_apply a

theorem self_extends (K R : Type) [Field K] [CommRing R] [Algebra K R] :
    Scalar.Extends K K (RingHom.id R) :=
  ⟨Algebra.TensorProduct.lid K R,fun x => one_smul K x⟩

theorem self_action (X : G.AlgebraAction R) (x : R) :
    (X.alongHom (unitIso G).inv).ρ ((RingHom.id R) x) =
      (self_extends K R).coactionMap A (X.ρ x) := by
  change Algebra.TensorProduct.map (AlgHom.id K R) includeRight (X.ρ x) = _
  generalize X.ρ x = z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul r a => rw [Algebra.TensorProduct.map_tmul,Scalar.Extends.coactionMap_tmul]; rfl

theorem self_intertwines (X : G.AlgebraAction R) : (unitIso G).Intertwines X.rep
    (X.alongHom (unitIso G).inv).rep (LinearEquiv.refl K R) := by
  intro g x
  have he := along_intertwines (unitIso G).reverse X ((unitIso G).hom.point g) x
  change (X.alongHom (unitIso G).inv).rep.onPoints _ x =
    X.rep.onPoints ((unitIso G).inv.point ((unitIso G).hom.point g)) x at he
  rw [Isomorphism.inv_point] at he
  exact he.symm

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem height_closed (red : G.Reductive) (X : G.AlgebraAction R) {F : G.Flag}
    (d : F.Data) (m : ℤ) : (height red X).space m = d.W X.rep m := by
  let j := unitIso G
  obtain ⟨b⟩ := (j.moveFlag F).data_exists (red.extendField K)
  have hp : j.Preserves F (j.moveFlag F) :=
    ⟨fun x => (j.move_range F x).symm,fun x => (j.move_plus F x).symm⟩
  obtain ⟨c⟩ := hp.align (red.extendField K)
  exact Submodule.ext fun x => (mem_height (self_extends K R) (self_action X) b red m x).trans
    (c.W d b (self_intertwines X) m x).symm

end
end PhaseTwo.HeightField
