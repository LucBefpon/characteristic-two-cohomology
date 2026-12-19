import CharTwo.GeoCentralizer
import CharTwo.GeoTorsion
import CharTwo.ScalarReductive

/-!
# Transport along nearby embeddings of the algebraic closure

We compare two scalar extensions of points on a group defined over K.
Odd torsion values in the field are rigid, and the two transported
families of torus points differ by a single conjugation.
-/
namespace CharTwo.Geometric
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.Point
open scoped TensorProduct
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}


variable {L S : Type} [Field L] [Algebra K L] [Algebra L R] [IsScalarTower K L R]
    [CommRing S] [Algebra K S] [Algebra L S] [IsScalarTower K L S]

def transfer (G : AffineGroup K A) (k : S →ₐ[K] R) :
    (G.extendField L).Point S →* (G.extendField L).Point R :=
  (G.restrictPoint L R).symm.toMonoidHom.comp
    ((Point.extend k).comp (G.restrictPoint L S).toMonoidHom)

theorem transfer_eval (k : S →ₐ[K] R) (x : (G.extendField L).Point S) (a : A) :
    (transfer G k x).eval (1 ⊗ₜ[K] a) = k (x.eval (1 ⊗ₜ[K] a)) := by
  change ((G.restrictPoint L R).symm (Point.extend k (G.restrictPoint L S x))).eval _ = _
  rw [restrictPoint_symm_eval,map_one,one_mul,extend_eval,restrictPoint_eval]

structure Nearby (g : L →ₐ[K] R) : Prop where
  near : ∀ c, g c - algebraMap L R c ∈ nilradical R

variable {g : L →ₐ[K] R}

theorem Nearby.reduces (h : Nearby g) (t : (G.extendField L).Point L) :
    reduce (nilradical R) (transfer G g t) = reduce (nilradical R) (base R t) := by
  apply Point.ext
  apply Scalar.ext L
  intro a
  rw [reduce,extend_eval,extend_eval,transfer_eval]
  exact Ideal.Quotient.eq.mpr (h.near _)

theorem odd_square {n : ℕ} (ho : Odd n) {x y : R} (hx : x^n = 1) (hy : y^n = 1)
    (he : x^2 = y^2) : x = y := by
  obtain ⟨k,rfl⟩ := ho
  have hf : x^(2*k+1+1) = y^(2*k+1+1) := by
    rw [show 2*k+1+1 = 2*(k+1) from by omega,pow_mul,he,pow_mul]
  rwa [pow_succ,hx,one_mul,pow_succ,hy,one_mul] at hf

variable [Nontrivial R] [CharP L 2]

omit [IsScalarTower K L R] in
theorem Nearby.same_odd (h : Nearby g) {n : ℕ} (ho : Odd n) {a : L} (ha : a^n = 1) :
    g a = algebraMap L R a := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap L R) 2 (by decide)
  obtain ⟨m,hm⟩ := mem_nilradical.mp (h.near a)
  have hf := pow_eq_zero_of_le (Nat.lt_two_pow_self (n := m)).le hm
  rw [sub_pow_expChar_pow (p := 2),sub_eq_zero] at hf
  clear hm
  induction m with
  | zero => simpa using hf
  | succ m ih =>
    rw [pow_succ,pow_mul,pow_mul] at hf
    apply ih
    apply odd_square ho _ _ hf
    · rw [← pow_mul,mul_comm,pow_mul,← map_pow,ha,map_one,one_pow]
    rw [← pow_mul,mul_comm,pow_mul,← map_pow,ha,map_one,one_pow]

theorem Nearby.matches [Algebra.FiniteType K A] {r : ℕ}
    (h : Nearby g) (T : (G.extendField L).Torus r) :
    ∃ u : (G.extendField L).Point R, ∀ t : OddPoint L r,
      u * transfer G g (T.τ t.val) * u⁻¹ = base R (T.τ t.val) := by
  have hc (i j : OddPoint L r) : Commute (T.τ i.val) (T.τ j.val) :=
    (Commute.all _ _).map T.τ
  obtain ⟨u,_,hu⟩ := align (fun i : OddPoint L r => T.τ i.val)
    (fun i => transfer G g (T.τ i.val)) (fun i j => (hc i j).map _) hc (by
      intro i
      obtain ⟨n,ho,hi⟩ := i.property
      have he : T.τ i.val ^ n = 1 := by rw [← map_pow,hi,map_one]
      exact ⟨n,ho,by rw [← map_pow,he,map_one],he⟩) (fun i => h.reduces _)
  exact ⟨u,hu⟩


end
end CharTwo.Geometric
