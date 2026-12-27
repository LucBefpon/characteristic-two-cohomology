import PhaseTwo.HeightCartan

/-! # Geometric comparison on the actual tensor product of the ground algebra -/
namespace PhaseTwo.CohomologyHeight
noncomputable section
open CharTwo CharTwo.AffineGroup HeightField HeightGraded FrobeniusAction
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A}
variable {R : Type} [CommRing R] [Algebra K R]

variable {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
  {S : Type} [CommRing S] [Algebra L S]

section
variable {e : R →+* S} (h : Scalar.Extends K L e)

omit [CharP K 2] [CharP L 2] [IsAlgClosed L] in
theorem mem_tensor {P : Submodule K R} {Q : Submodule L S} (hP : extendSpace h P = Q)
    (z : L ⊗[K] R) :
    h.equiv z ∈ Q ↔ z ∈ P.baseChange L := by
  subst Q
  refine ⟨?_,fun hz => ⟨z,hz,rfl⟩⟩
  rintro ⟨w,hw,he⟩
  exact h.equiv.injective he ▸ hw

variable {X : G.AlgebraAction R} {U : G.frobeniusTwist.AlgebraAction R}
  {Y : (G.extendField L).AlgebraAction S}
  {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
  {I : ℤ → Submodule L S} {Q : ℕ → Submodule L S}
  {F : (G.extendField L).Flag} {d : F.Data}

def basePresentation (s : G.Smooth) (hu : X.Over U G.relativeFrobenius (AlgHom.id K R))
    (he : ∀ x, Y.ρ (e x) = h.coactionMap A (X.ρ x))
    (hj : ∀ m, extendSpace h (J m) = I m) (hp : ∀ q, extendSpace h (P q) = Q q)
    (u : Presentation (s.extendField L) d Y I Q) :
    Presentation (s.extendField L) d (action L X)
      (fun m => (J m).baseChange L) (fun q => (P q).baseChange L) :=
  u.pull (factors (scalar_factor L s hu) (s.extendField L))
    (rational_base h he) (fun m => mem_tensor h (hj m)) (fun q => mem_tensor h (hp q))

omit [CharP K 2] [CharP L 2] [IsAlgClosed L] in
theorem tensor_square {D E : Type} [CommRing D] [Algebra K D] [CommRing E] [Algebra L E]
    {i : D →+* E} (b : Scalar.Extends K L i) (f : R ≃ₐ[K] D) (g : S ≃ₐ[L] E)
    (hf : ∀ x, g (e x) = i (f x)) (z : L ⊗[K] R) :
    b.equiv (Algebra.TensorProduct.map (AlgHom.id L L) f.toAlgHom z) = g (h.equiv z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul c x =>
    rw [Algebra.TensorProduct.map_tmul,b.equiv_tmul,h.equiv_tmul,map_smul,hf]
    rfl

end

end
end PhaseTwo.CohomologyHeight
