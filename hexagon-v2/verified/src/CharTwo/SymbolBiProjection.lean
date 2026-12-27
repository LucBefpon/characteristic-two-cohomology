import CharTwo.SymbolTopFunction

/-!
# The explicit tensor-valued two-sided quotient maps

Each component is constructed by expressing the matrix function as
a tensor of regular sections. Evaluation on the two variables detects
equality and directly proves equivariance, transposition under inversion,
and the normalization of the leading pure tensor.
-/
namespace CharTwo.AffineGroup.BigCell
open Symbol
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A Λ : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {W : Weights K (G.Point K) Λ} (B : BigCell W) {m : ℕ}

/-- A two-sided factor with the two prescribed highest weights. -/
abbrev Factor (W : Weights K (G.Point K) Λ) (i : Λ × Λ) :=
  ↥(G.Induced W i.1) ⊗[K] ↥(G.Induced W i.2)

def asFunction (W : Weights K (G.Point K) Λ) (i : Λ × Λ) :
    Factor W i →ₗ[K] G.Point K × G.Point K → K :=
  (Box (G.Induced W i.1) (G.Induced W i.2)).subtype.comp (Box.tensor _ _)

theorem asFunction_tensor (i : Λ × Λ) (l : G.Induced W i.1) (r : G.Induced W i.2)
    (x y : G.Point K) :
    asFunction W i (l ⊗ₜ[K] r) (x,y) = l.val x * r.val y := rfl

theorem asFunction_injective (i : Λ × Λ) [Module.Finite K (G.Induced W i.1)] :
    Function.Injective (asFunction W i) :=
  (Box _ _).subtype_injective.comp (Box.injective _ _)

theorem asFunction_comm (i : Λ × Λ) (w : Factor W i) (z : G.Point K × G.Point K) :
    asFunction W i.swap (TensorProduct.comm K _ _ w) z = asFunction W i w z.swap := by
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,map_add,Pi.add_apply,Pi.add_apply,ha,hb]
  | tmul f g => exact mul_comm (g.val z.1) (f.val z.2)

theorem asFunction_move (i : Λ × Λ) (w : Factor W i) (g z : G.Point K × G.Point K) :
    asFunction W i (TensorProduct.map (inducedAct W i.1 g.1) (inducedAct W i.2 g.2) w) z =
      asFunction W i w (g⁻¹*z) := by
  induction w using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add,map_add,map_add,Pi.add_apply,Pi.add_apply,ha,hb]
  | tmul f k => rw [TensorProduct.map_tmul]; rfl

variable (i : Λ × Λ) (hi : B.weights.ht i = 2*m)

def intoBox (hi : B.weights.ht i = 2*m) :
    (B.stages (m+1)).space →ₗ[K] Box (G.Induced W i.1) (G.Induced W i.2) :=
  ((B.decomposition.matrix B.test i).domRestrict (B.stages (m+1)).space).codRestrict _ fun x =>
    B.matrix_mem B.test i x.val (by rw [hi,← heightCut_succ]; exact x.property)

variable [Module.Finite K (G.Induced W i.1)]

def component (hi : B.weights.ht i = 2*m) :
    (B.stages (m+1)).space →ₗ[K] Factor W i :=
  (Box.equiv _ _).symm.toLinearMap.comp (B.intoBox i hi)

theorem component_apply (x : (B.stages (m+1)).space) :
    asFunction W i (B.component i hi x) = B.decomposition.matrix B.test i x.val :=
  congrArg (fun z : Box (G.Induced W i.1) (G.Induced W i.2) => z.val)
    (Box.inverse_apply _ _ (B.intoBox i hi x))

theorem component_zero (x : (B.stages (m+1)).space) :
    B.component i hi x = 0 ↔ B.decomposition.matrix B.test i x.val = 0 := by
  rw [← B.component_apply i hi x,← map_zero (asFunction W i),(asFunction_injective i).eq_iff]

theorem component_act (g : G.Point K × G.Point K) (x y : (B.stages (m+1)).space)
    (h : G.biaction g x.val = y.val) :
    TensorProduct.map (inducedAct W i.1 g.1) (inducedAct W i.2 g.2) (B.component i hi x) =
      B.component i hi y := by
  apply asFunction_injective i
  funext z
  rw [asFunction_move,B.component_apply,B.component_apply,← h,B.matrix_act]

theorem component_inv [Module.Finite K (G.Induced W i.swap.1)] (hi' : B.weights.ht i.swap = 2*m)
    (x : (B.stages (m+1)).space) :
    B.component i hi ((B.stages (m+1)).act x) =
      TensorProduct.comm K _ _ (B.component i.swap hi' x) := by
  apply asFunction_injective i
  funext z
  have h := asFunction_comm i.swap (B.component i.swap hi' x) z
  refine Eq.trans ?_ h.symm
  rw [B.component_apply,B.component_apply]
  exact B.matrix_inv i _ _

theorem component_pure (x : (B.stages (m+1)).space)
    (hx : B.weights.Highest G.biaction i x.val) (hn : B.n.eval x.val = 1)
    (l : NormalSection W i.1) (r : NormalSection W i.2) :
    B.component i hi x = l.f ⊗ₜ[K] r.f := by
  apply asFunction_injective i
  funext z
  rw [B.component_apply]
  exact B.matrix_product hx hn l r z.1 z.2

theorem component_other (x : (B.stages (m+1)).space) {j : Λ × Λ}
    (hx : B.weights.Highest G.biaction j x.val) (hj : B.weights.ht j = 2*m)
    (hne : i ≠ j) : B.component i hi x = 0 :=
  (B.component_zero i hi x).mpr (B.highest_matrix_zero _ _ _ hx hne (hj.trans hi.symm).le)

end
end CharTwo.AffineGroup.BigCell
