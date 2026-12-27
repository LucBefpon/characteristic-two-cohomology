import PhaseTwo.DerivedCoverRootKernel

/-!
# Averaging a regular function over a finite diagonalizable kernel

The calculation is functorial on arbitrary test rings and uses the
coefficient of the identity, which makes sense in every characteristic.
-/
namespace PhaseTwo.ManuscriptNormal
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.DerivedCover
open Algebra.TensorProduct
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 630000

variable {K A B C R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {Y : AffineGroup K B} {D : AffineGroup K C}
    {F : G.Flag} {d : F.Data} {π : Y.Hom G}

def trans (j : D.Hom Y) (x : Y.Point R) : Y.Point (C ⊗[K] R) :=
  j.point (Point.extend includeLeft D.generic) * Point.extend includeRight x

def avg (j : D.Hom Y) (r : C →ₗ[K] K) (b : B) : B :=
  slice (r.comp j.pull.toLinearMap) (Y.Δ b)

theorem avg_eval (j : D.Hom Y) (r : C →ₗ[K] K) (b : B) (x : Y.Point R) :
    x.eval (avg j r b) = slice r ((trans j x).eval b) := by
  rw [avg,trans,Point.mul_eval]
  generalize Y.Δ b = t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add,hs,ht]
  | tmul u v =>
    rw [slice_tmul,map_smul,productMap_apply_tmul]
    change r (j.pull u) • x.eval v = slice r
      ((j.pull u ⊗ₜ[K] (1:R)) * ((1:C) ⊗ₜ[K] x.eval v))
    rw [tmul_mul_tmul,mul_one,one_mul,slice_tmul]

def Integral (D : AffineGroup K C) (r : C →ₗ[K] K) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra K S] (c : D.Point S) (a : C) (s : S),
    slice r (((Point.extend includeLeft D.generic * Point.extend includeRight c :
      D.Point (C ⊗[K] S))).eval a * ((1:C) ⊗ₜ[K] s)) = r a • s

theorem avg_shift (j : D.Hom Y) {r : C →ₗ[K] K} (h : Integral D r)
    (b : B) (x : Y.Point R) (c : D.Point R) :
    (j.point c * x).eval (avg j r b) = x.eval (avg j r b) := by
  rw [avg_eval,trans,map_mul,← mul_assoc]
  have e : Point.extend (includeRight : R →ₐ[K] C ⊗[K] R) (j.point c) =
      j.point (Point.extend includeRight c) := rfl
  rw [e,← map_mul,Point.mul_eval,avg]
  generalize Y.Δ b = t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add,hs,ht]
  | tmul u v =>
    rw [slice_tmul,map_smul,productMap_apply_tmul]
    exact h R c (j.pull u) (x.eval v)

theorem avg_mem (hπ : CentralIsogeny π) (j : D.Hom Y)
    (hj : ∀ (S : Type) [CommRing S] [Algebra K S],
      (j.point (R := S)).range = (π.point (R := S)).ker)
    {r : C →ₗ[K] K} (h : Integral D r) (b : B) : avg j r b ∈ π.pull.range := by
  apply (hπ.leftInvariants_eq _).mpr
  intro S _ _ x c hc
  obtain ⟨z,rfl⟩ := (show c ∈ (j.point (R := S)).range by rw [hj];exact hc)
  exact avg_shift j h b x z

end
end PhaseTwo.ManuscriptNormal
