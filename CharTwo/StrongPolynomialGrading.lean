import CharTwo.StrongPolynomial
import CharTwo.VertexHeightResidue

/-!
# The positive grading after adjoining a parameter of degree one

The coefficient in exponent n of a polynomial of total degree q has
degree q−n. No finite-dimensionality premise is imposed on the pieces.
-/
namespace CharTwo.Vertex.Adjoin
noncomputable section
open Polynomial Regular Free
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  {H : ℤ → R → Prop} (G : Grading (algebraMap K R) H)


def piece (H : ℤ → R → Prop) (q : ℤ) (p : Polynomial R) : Prop :=
  ∀ n : ℕ, H (q-n) (p.coeff n)

def part (q : ℤ) (p : Polynomial R) : Polynomial R :=
  AddMonoidAlgebra.ofCoeff (Finsupp.onFinset p.coeff.support
    (fun n => G.proj (q-n) (p.coeff n))
    (fun n hn => Finsupp.mem_support_iff.mpr fun he => hn (by rw [he,map_zero])))

theorem part_coeff (q : ℤ) (p : Polynomial R) (n : ℕ) :
    (part G q p).coeff n = G.proj (q-n) (p.coeff n) := rfl

def project (q : ℤ) : Polynomial R →+ Polynomial R where
  toFun := part G q
  map_zero' := FRegular.polynomial_ext fun n => by rw [part_coeff,coeff_zero,map_zero]
  map_add' p r := FRegular.polynomial_ext fun n => by simp only [part_coeff,coeff_add,map_add]

theorem project_coeff (q : ℤ) (p : Polynomial R) (n : ℕ) :
    (project G q p).coeff n = G.proj (q-n) (p.coeff n) := rfl

theorem pure {q : ℤ} {p : Polynomial R} (hp : piece H q p) (r : ℤ) :
    project G r p = if r = q then p else 0 := by
  apply FRegular.polynomial_ext
  intro n
  rw [project_coeff,G.on_pure (hp n)]
  by_cases h : r = q
  · rw [h,ite_eq_left rfl,ite_eq_left rfl]
  rw [ite_eq_right h,ite_eq_right (by omega : r-(n:ℤ) ≠ q-n),coeff_zero]

theorem recover (p : Polynomial R) :
    ∃ S : Finset ℤ, ∑ q ∈ S, project G q p = p := by
  classical
  choose T ht using fun n => G.decompose (p.coeff n)
  let U := fun n : ℕ => (T n).image (fun i => i+(n:ℤ))
  let S := p.coeff.support.biUnion U
  refine ⟨S,FRegular.polynomial_ext fun n => ?_⟩
  rw [finsetSum_coeff]
  simp only [project_coeff]
  by_cases hn : n ∈ p.coeff.support
  · have hs : U n ⊆ S := fun _ hx => Finset.mem_biUnion.mpr ⟨n,hn,hx⟩
    have hz (q : ℤ) (_ : q ∈ S) (hq : q ∉ U n) : G.proj (q-n) (p.coeff n) = 0 := by
      have he := congrArg (G.proj (q-n)) (ht n)
      rw [map_sum] at he
      rw [← he]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [G.on_pure (G.homogeneous i _)]
      exact ite_eq_right fun e => hq (Finset.mem_image.mpr ⟨i,hi,by omega⟩)
    rw [← Finset.sum_subset hs hz]
    dsimp only [U]
    rw [Finset.sum_image (by intro i _ j _ h; exact add_right_cancel h)]
    simp only [add_sub_cancel_right,ht]
  simp only [Finsupp.notMem_support_iff.mp hn,map_zero,Finset.sum_const_zero]

include G in
theorem product {i j : ℤ} {p r : Polynomial R} (hp : piece H i p) (hr : piece H j r) :
    piece H (i+j) (p*r) := by
  intro n
  change (p*r).coeff n ∈ G.part _
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun k hk => ?_
  have h : k.1 + k.2 = n := Finset.mem_antidiagonal.mp hk
  rw [show i+j-(n:ℤ) = (i-k.1)+(j-k.2) by omega]
  exact G.multiply (hp _) (hr _)

include G in
theorem constants {q : ℤ} {x : R} (hx : H q x) : piece H q (C x) := by
  intro n
  rw [coeff_C]
  by_cases hn : n = 0
  · simpa only [hn,Nat.cast_zero,sub_zero,ite_eq_left rfl]
  rw [ite_eq_right hn]
  exact (G.part _).zero_mem

include G in
theorem x_power (n : ℕ) : piece H n (X^n) := by
  intro i
  rw [coeff_X_pow]
  by_cases he : i = n
  · rw [he,ite_eq_left rfl,sub_self]
    simpa only [map_one] using G.scalar 1
  rw [ite_eq_right he]
  exact (G.part _).zero_mem

def grading : Grading (algebraMap K (Polynomial R)) (piece H) where
  proj := project G
  homogeneous _ _ _ := G.homogeneous _ _
  on_pure := pure G
  decompose := recover G
  multiply := product G
  scalar c := by
    rw [Polynomial.algebraMap_apply]
    exact constants G (G.scalar c)
  positive := by
    intro q p h hp
    exact FRegular.polynomial_ext fun n => (G.positive (by omega : q-n < 0) (hp n)).trans
      (coeff_zero n).symm

include G in
theorem connected (hc : Connected K H) : Connected K (piece H) := by
  intro p hp
  obtain ⟨c,hc⟩ := hc (p.coeff 0) (by simpa only [Nat.cast_zero,sub_zero] using hp 0)
  refine ⟨c,FRegular.polynomial_ext fun n => ?_⟩
  rw [Polynomial.algebraMap_apply,coeff_C]
  by_cases he : n = 0
  · rw [he,ite_eq_left rfl,hc]
  rw [ite_eq_right he]
  exact (G.positive (by omega : (0:ℤ)-n < 0) (hp n)).symm

end
end CharTwo.Vertex.Adjoin
