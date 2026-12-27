import PhaseTwo.ManuscriptNormalAverage
import PhaseTwo.DerivedCoverDiagonalization

/-!
# The kernel embedding and the value of averaging on involutions

The correction factor for a linear projection is a regular function of
the square. It has the prescribed value on every coset over an involution.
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
variable {A₀ : Type} [CommRing A₀] [Algebra K A₀] {G₀ : AffineGroup K A₀}
    {F₀ : G₀.Flag} {d₀ : F₀.Data}
open _root_.PhaseTwo.Rep

structure Kernel (D : AffineGroup K C) (π : Y.Hom G) where
  j : D.Hom Y
  onto : Function.Surjective j.pull
  range : ∀ (S : Type) [CommRing S] [Algebra K S],
    (j.point (R := S)).range = (π.point (R := S)).ker

theorem embedding (e : (SchemeKernel.equations π).scheme.Isomorphism D) :
    Nonempty (Kernel D π) := by
  let U := SchemeKernel.equations π
  refine ⟨⟨U.incl.comp e.inv,?_,?_⟩⟩
  · intro c
    obtain ⟨a,ha⟩ := e.coordinates.symm.surjective c
    obtain ⟨b,rfl⟩ := U.immersion a
    exact ⟨b,ha⟩
  intro S _ _
  rw [← SchemeKernel.range]
  apply Subgroup.ext
  intro z
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨e.inv.point a,rfl⟩
  rintro ⟨a,rfl⟩
  exact ⟨e.hom.point a,congrArg U.incl.point (e.inv_point a)⟩

theorem Kernel.over (q : Kernel D π) (z : D.Point R) : π.point (q.j.point z) = 1 :=
  show q.j.point z ∈ (π.point (R := R)).ker by rw [← q.range]; exact ⟨z,rfl⟩

abbrev along (j : D.Hom Y) (x : Y.Point K) : Y.Point C :=
  j.point D.generic * Point.extend (Algebra.ofId K C) x

theorem ground (j : D.Hom Y) (r : C →ₗ[K] K) (b : B) (x : Y.Point K) :
    x.eval (avg j r b) = r ((along j x).eval b) := by
  rw [avg,along,Point.mul_eval]
  generalize Y.Δ b = t
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add,hs,ht]
  | tmul u v =>
    rw [slice_tmul,map_smul,productMap_apply_tmul]
    change r (j.pull u) * x.eval v = r (j.pull u * algebraMap K C (x.eval v))
    rw [mul_comm, mul_comm (j.pull u),← Algebra.smul_def,map_smul,smul_eq_mul]

theorem Kernel.factor (q : Kernel D π) (hπ : CentralIsogeny π)
    (z : C) : ∃ b : B, ∀ (x : Y.Point K), x^2 = 1 →
      (along q.j x).eval b = (D.generic ^ 2).eval z := by
  obtain ⟨b,rfl⟩ := q.onto z
  refine ⟨(Y.generic ^ 2).eval b,fun x hx => ?_⟩
  let y := along q.j x
  have he : y^2 = q.j.point (D.generic^2) := by
    have hc := Subgroup.mem_center_iff.mp (hπ.central _ _ (q.over D.generic))
    have hco : Commute (q.j.point D.generic) (Point.extend (Algebra.ofId K C) x) :=
      (hc _).symm
    change (q.j.point D.generic * Point.extend (Algebra.ofId K C) x)^2 = _
    rw [hco.mul_pow,← map_pow,← map_pow,hx,map_one,mul_one]
  change (Point.extend y.eval (Y.generic^2)).eval b = _
  rw [map_pow,extend_generic,he]
  rfl

end
end PhaseTwo.ManuscriptNormal
