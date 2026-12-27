import PhaseTwo.ManuscriptCentralParameters
import PhaseTwo.ManuscriptOrbitTrace

/-!
# Characters in the annihilator of the simple coroots

Multiplication by a common odd index is invisible in the ground field.
It allows an integral projection from the full character lattice to
the annihilator without requiring a simply connected derived group.
-/
namespace PhaseTwo.ManuscriptTrace
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 160000

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}

open CharTwo.PhaseTwo.AC CharTwo.Symbol CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.ManuscriptCentral
variable {F : G.Flag} {d : F.Data} {f : A}

open _root_.PhaseTwo.ManuscriptOrbit.Trace (value)

def annihilator (d : F.Data) (b : F.P) : Prop :=
  ∀ i : Node d, Lattice.pair b (d.coroot i.val) = 0

def simpleSpan (d : F.Data) := Submodule.span K
  (Set.range (fun i : Node d => fun k => (d.coroot i.val k : K)))

theorem singleton {b : F.P} (h : annihilator d b) :
    ∀ a ∈ simpleRoots d.roots, ∀ c ∈ ({b} : Finset F.P), d.rootReflection a c ∈ ({b} : Finset F.P) := by
  intro a ha c hc
  rw [Finset.mem_singleton] at hc ⊢
  rw [hc,reflection_apply,h ⟨a,ha⟩,zero_smul,sub_zero]

theorem value_sum {r : ℕ} {ι : Type} (x : Fin r → K) (s : Finset ι) (a : ι → CharTwo.Lattice r) :
    value (∑ i ∈ s, a i) x = ∑ i ∈ s, value (a i) x := by
  simp only [value,Finset.sum_apply,Int.cast_sum,Finset.sum_mul]
  exact Finset.sum_comm

theorem value_smul {r : ℕ} (a : CharTwo.Lattice r) (x : Fin r → K) (m : ℤ) :
    value (m • a) x = (m : K) * value a x := by
  simp only [value,Pi.smul_apply,smul_eq_mul,Int.cast_mul,mul_assoc,Finset.mul_sum]

theorem value_sub {r : ℕ} (a b : CharTwo.Lattice r) (x : Fin r → K) :
    value (a-b) x = value a x - value b x := by
  simp only [value,Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]

variable [CharP K 2]

theorem outside (w : OddWeights d) (x : Fin F.rank → K) (hx : x ∉ simpleSpan d) :
    ∃ b : F.P, annihilator d b ∧ value b x ≠ 0 := by
  by_contra! h
  let m : ℤ := (2*w.r+1 : ℕ)
  have hm : (m : K) = 1 := by
    unfold m
    push_cast
    rw [CharTwo.two_eq_zero,zero_mul,zero_add]
  have hc (c : F.P) : value c x =
      ∑ i : Node d, (Lattice.pair c (d.coroot i.val) : K) * value (w.weight i) x := by
    let z := fun i : Node d => Lattice.pair c (d.coroot i.val) • w.weight i
    have hb : annihilator d (m • c - ∑ i, z i) := by
      intro j
      rw [sub_pair,smul_pair,sum_pair,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
      · dsimp only [z]
        rw [smul_pair,w.pair,ite_eq_left rfl,mul_comm,sub_self]
      intro i _ hne
      dsimp only [z]
      rw [smul_pair,w.pair,ite_eq_right hne,mul_zero]
    have he := h _ hb
    rw [value_sub,value_smul,hm,one_mul,sub_eq_zero,value_sum] at he
    exact he.trans (Finset.sum_congr rfl (fun i _ => value_smul _ _ _))
  apply hx
  refine (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨fun i => value (w.weight i) x,?_⟩
  funext k
  have he := hc (Pi.single k 1)
  have hv : value (Pi.single k 1) x = x k := by simp [value,Pi.single_apply]
  have hp (a : F.P) : Lattice.pair (Pi.single k 1) a = a k := by simp [Lattice.pair,Pi.single_apply]
  rw [hv] at he
  simp only [hp] at he
  rw [Finset.sum_apply]
  refine (Finset.sum_congr rfl ?_).trans he.symm
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,mul_comm]

end
end PhaseTwo.ManuscriptTrace
