import CharTwo.VertexRegularWeighted
import CharTwo.VertexModuleParameters
import CharTwo.VertexNormalize
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Homogeneous normalization of a connected positive grading

Take powers of all positive components of algebra generators so that
they have a common degree. The original algebra is integral over the
result, so linear elimination gives homogeneous parameters of that
degree. This proof does not require generation in small degrees.
-/

noncomputable section
namespace CharTwo.Vertex.Free

open Regular Normalize MvPolynomial
set_option autoImplicit false

variable {σ K R : Type} [Field K] [CommRing R] [Algebra K R]
    {H : ℤ → R → Prop} {d : ℕ} {r : σ → R}

/-- The degree-zero part consists of scalars. -/
def Connected (K : Type) [Field K] [Algebra K R] (H : ℤ → R → Prop) : Prop :=
  ∀ x : R, H 0 x → ∃ c : K, algebraMap K R c = x

/-- A polynomial normalization with variables all of degree d. -/
structure System (K : Type) [Field K] [Algebra K R] (H : ℤ → R → Prop)
    (d : ℕ) (r : σ → R) : Prop where
  pos : 0 < d
  degree (i) : H d (r i)
  injective : Function.Injective (aeval (R := K) r)
  finite : (aeval (R := K) r).toRingHom.Finite

variable (G : Grading (algebraMap K R) H)

include G in
theorem uniform_family [Algebra.FiniteType K R] (hc : Connected K H) :
    ∃ (d : ℕ) (ι : Type) (_ : Fintype ι) (v : ι → R), 0 < d ∧
      (∀ i, H d (v i)) ∧ Algebra.IsIntegral (base K v) R := by
  classical
  obtain ⟨S,hS⟩ := Algebra.FiniteType.out (R := K) (A := R)
  choose T hT using G.decompose
  let m (x : R) := (T x).sup Int.toNat
  let M := S.sup m
  let d := M.factorial
  let I := ↥S × Fin M
  let v : I → R := fun k => G.proj ((k.2.val + 1 : ℕ) : ℤ) k.1.val ^ (d / (k.2.val+1))
  have hd : 0 < d := Nat.factorial_pos _
  refine ⟨d,I,inferInstance,v,hd,?_,?_⟩
  · intro i
    have he : d / (i.2.val+1) * (i.2.val+1) = d :=
      Nat.div_mul_cancel (Nat.dvd_factorial (Nat.succ_pos _) i.2.isLt)
    have hh := G.power (G.homogeneous ((i.2.val+1 : ℕ) : ℤ) i.1.val) (d / (i.2.val+1))
    rw [← Nat.cast_mul,he] at hh
    exact hh
  let B := base K v
  have integral {z : R} (hz : z ∈ B) : IsIntegral B z :=
    isIntegral_algebraMap (R := ↥B) (x := ⟨z,hz⟩)
  constructor
  intro x
  have hx : x ∈ Algebra.adjoin K (S : Set R) := by rw [hS];trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rw [← hT y]
    refine IsIntegral.sum _ fun q hq => ?_
    by_cases hp : 0 < q
    · have hq' : q.toNat ≤ m y := Finset.le_sup (f := Int.toNat) hq
      have hy' : m y ≤ M := Finset.le_sup (f := m) hy
      have hdiv : q.toNat ∣ d := Nat.dvd_factorial (by omega) (hq'.trans hy')
      apply IsIntegral.of_pow (Nat.div_pos (Nat.le_of_dvd hd hdiv) (by omega))
      apply integral
      let k : I := (⟨y,hy⟩,⟨q.toNat-1,by omega⟩)
      have he : k.2.val+1 = q.toNat := by change q.toNat-1+1 = _;omega
      have hv := mem_base (K := K) v k
      unfold v at hv
      rw [he,Int.toNat_of_nonneg hp.le] at hv
      exact hv
    by_cases h0 : q = 0
    · subst q
      obtain ⟨c,he⟩ := hc _ (G.homogeneous 0 y)
      rw [← he]
      exact integral (B.algebraMap_mem c)
    rw [G.positive (by omega) (G.homogeneous q y)]
    exact integral B.zero_mem
  | algebraMap c => exact integral (B.algebraMap_mem c)
  | add _ _ _ _ ha hb => exact ha.add hb
  | mul _ _ _ _ ha hb => exact ha.mul hb

include G in
theorem system_exists [IsAlgClosed K] [Nontrivial R] [Algebra.FiniteType K R]
    (hc : Connected K H) :
    ∃ (d : ℕ) (σ : Type) (_ : Fintype σ) (r : σ → R), System K H d r := by
  obtain ⟨d,ι,hι,v,hd,hv,hi⟩ := uniform_family G hc
  obtain ⟨σ,hσ,r,hr,hj,hf⟩ := normalize_core (G.part d) (Fintype.card ι+1)
    ι (Nat.lt_succ_self _) v hv hi
  exact ⟨d,σ,hσ,r,hd,hr,hj,hf⟩

variable [Fintype σ]

theorem System.finite_residue (h : System K H d r) :
    Module.Finite K (R ⧸ generated r Finset.univ) := finite_residue_of_finite h.finite

/-- The regularity and sharp socle assertion for homogeneous parameter
systems. This is the remaining commutative algebra input on C. -/
def RegularSocle (K : Type) [Field K] [Algebra K R] (H : ℤ → R → Prop) : Prop :=
  ∀ (d : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ] (r : σ → R),
    System K H d r → Chain r ∅ ∧ SocleLimit r H ((d-1)*Fintype.card σ)

include G in
theorem presentation_of_socle [IsAlgClosed K] [Nontrivial R] [Algebra.FiniteType K R]
    (hc : Connected K H) (hs : RegularSocle K H) :
    ∃ (d : ℕ) (σ B : Type) (_ : Fintype σ) (_ : Fintype B)
      (w : B → ℕ) (r : σ → R) (g : B → R), Presentation K H d w r g := by
  classical
  obtain ⟨d,σ,hσ,r,hp⟩ := system_exists G hc
  obtain ⟨hr,hb⟩ := hs d σ r hp
  let := hp.finite_residue
  obtain ⟨B,hB,w,g,P⟩ := presentation_of_regular G hp.pos hp.degree hr
    (G.top_of_socle_limit hp.degree hb)
  exact ⟨d,σ,B,hσ,hB,w,r,g,P⟩

end CharTwo.Vertex.Free
