import CharTwo.SymbolPGLEven

/-!
# Linear forms of the inverse scalar twist

The ordered pair v,u is used so columns in the action matrix have
their ordinary order.
-/
namespace CharTwo.PGL2.LinearPlane
noncomputable section
set_option autoImplicit false
open MvPolynomial
variable {K T : Type} [Field K] [CommRing T] [Algebra K T]

def linear (a b : K) : P K := a • X (1 : Fin 2) + b • X 0

theorem unique {a b c d : K} (e : linear a b = linear c d) : a = c ∧ b = d := by
  have test (x y : K) : a*y + b*x = c*y + d*x := by
    have h := congrArg (aeval (R := K) ![x,y]) e
    rw [linear,linear,map_add,map_add,map_smul,map_smul,map_smul,map_smul,
      aeval_X,aeval_X] at h
    exact h
  exact ⟨by simpa using test 0 1,by simpa using test 1 0⟩

theorem span {p : P K} (hp : p.IsHomogeneous 1) : ∃ a b, linear a b = p := by
  have h := (mem_homogeneousSubmodule _ _).mpr hp
  clear hp
  rw [homogeneousSubmodule_one_eq_span_X] at h
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    fin_cases i
    · exact ⟨0,1,by simp [linear]⟩
    · exact ⟨1,0,by simp [linear]⟩
  | zero => exact ⟨0,0,by simp [linear]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨a+c,b+d,by simp only [linear,add_smul];rw [add_add_add_comm]⟩
  | smul c x _ hx =>
    obtain ⟨a,b,rfl⟩ := hx
    exact ⟨c*a,c*b,by simp only [linear,smul_add,mul_smul]⟩

variable [CharP K 2] [IsAlgClosed K] (j : P K ≃+* T)
    (hc : ∀ a : K, j (algebraMap K (P K) (a^2)) = algebraMap K T a)

include hc in
omit [CharP K 2] [IsAlgClosed K] in
theorem transform (a b : K) :
    j (linear (a^2) (b^2)) = a • j (X 1) + b • j (X 0) := by
  rw [linear,map_add,Algebra.smul_def,Algebra.smul_def (b^2),map_mul,map_mul,hc,hc,
    Algebra.smul_def,Algebra.smul_def]

include hc in
theorem basis {p : P K} (hp : p.IsHomogeneous 1) :
    ∃! x : Fin 2 → K, j p = x 0 • j (X 1) + x 1 • j (X 0) := by
  obtain ⟨a,b,h⟩ := span hp
  obtain ⟨c,hc'⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
  obtain ⟨d,hd'⟩ := IsAlgClosed.exists_pow_nat_eq b (by decide : 0 < 2)
  have he : j p = c • j (X 1) + d • j (X 0) := by
    rw [←transform j hc,hc',hd',h]
  refine ⟨![c,d],he,fun x hx => ?_⟩
  rw [←transform j hc] at he hx
  have e := unique (j.injective (hx.symm.trans he))
  have hs (y z : K) (h : y^2 = z^2) : y = z := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h'|h'
    · exact h'
    rwa [CharTwo.neg_eq] at h'
  funext i
  fin_cases i
  · exact hs _ _ e.1
  · exact hs _ _ e.2

end
end CharTwo.PGL2.LinearPlane
