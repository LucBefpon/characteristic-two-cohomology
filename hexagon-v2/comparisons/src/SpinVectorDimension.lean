import SpinSplitLie
import PhaseTwo.ManuscriptLateSpinMatrix

/-!
# The dimension comparison in types B and D

The trace coordinate is missing from the ordinary differential in
characteristic two. Use the independent scalar t for this one coordinate,
solely for a vector-space dimension comparison.
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison
noncomputable section
open CharTwo CharTwo.AffineGroup
open Orthogonal (Slot Form Space Alternating e f)
open Minors (Letter)
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {n : ℕ} {alt : Bool}

def axisPair (K : Type) [Field K] (k : Fin n) : Form n K :=
  fun i j => if (i = e k ∧ j = f k) ∨ (i = f k ∧ j = e k) then 1 else 0

theorem axis_alt (k : Fin n) : Alternating (axisPair K k) := by
  constructor
  · intro i j
    simp only [axisPair]
    congr 1
    exact propext (by tauto)
  intro i
  rcases i with ⟨j,b⟩
  cases b <;> simp [axisPair,e,f]

theorem axis_entry (k i : Fin n) : axisPair K k (e i) (f i) = if i = k then 1 else 0 := by
  simp [axisPair,e,f]

variable [CharP K 2]

def augment [IsAlgClosed K] [Algebra.FiniteType K A] (M : Orthogonal.Vector d n alt) : G.lie →ₗ[K] (Form n K × Space n K) where
  toFun x := (M.P x + M.t x • axisPair K M.L,M.v x)
  map_add' x y := by
    refine Prod.ext ?_ (M.v_add x y)
    simp only [Prod.fst_add,M.P_add,map_add,add_smul,add_add_add_comm]
  map_smul' u x := by
    refine Prod.ext ?_ (M.v_smul x u)
    simp only [Prod.smul_fst,M.P_smul,map_smul,smul_add,smul_eq_mul,mul_smul,RingHom.id_apply]

def interleave : (ambient K n alt).lie →ₗ[K] (Form n K × Space n K) where
  toFun x := (fun i j => pPart x (Sp.place i) (Sp.place j),fun i => vPart x (Sp.place i))
  map_add' x y := by rw [map_add,map_add]; rfl
  map_smul' u x := by rw [map_smul,map_smul]; rfl

theorem interleave_injective :
    Function.Injective (interleave (K := K) (n := n) (alt := alt)) := by
  intro x y he
  apply entries_ext
  · ext i j
    obtain ⟨a,rfl⟩ := (Sp.place_bijective n).2 i
    obtain ⟨b,rfl⟩ := (Sp.place_bijective n).2 j
    exact congrFun (congrFun (congrArg Prod.fst he) a) b
  funext i
  obtain ⟨a,rfl⟩ := (Sp.place_bijective n).2 i
  exact congrFun (congrArg Prod.snd he) a

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem fill (M : Orthogonal.Vector d n alt) (p : Form n K) (hp : Alternating p)
    (v : Space n K) (hv : alt = true → v = 0) :
    ∃ x, augment M x = (p,v) := by
  let t := ∑ i, p (e i) (f i)
  let q := p - t • axisPair K M.L
  have ha : Alternating q := by
    constructor
    · intro i j
      simp only [q,Pi.sub_apply,Pi.smul_apply,hp.symm i j,(axis_alt M.L).symm i j]
    intro i
    simp only [q,Pi.sub_apply,Pi.smul_apply,hp.diag,(axis_alt M.L).diag,smul_zero,sub_zero]
  have hz : ∑ i, q (e i) (f i) = 0 := by
    simp only [q,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,axis_entry]
    simp [mul_ite,t]
  obtain ⟨x,hx,hw,ht⟩ := M.realize q ha hz v hv t
  refine ⟨x,?_⟩
  change (M.P x + M.t x • axisPair K M.L,M.v x) = _
  rw [hx,ht,hw,show q + t • axisPair K M.L = p from sub_add_cancel _ _]

theorem vector_bound (M : Orthogonal.Vector d n alt) :
    Module.finrank K (ambient K n alt).lie ≤ Module.finrank K G.lie := by
  apply bound_from_coordinates interleave (augment M) interleave_injective
  intro x
  obtain ⟨hp,hv,_⟩ := entries x
  apply fill M (interleave x).1 _ (interleave x).2
  · intro he
    funext i
    exact congrFun (hv he) (Sp.place i)
  exact ⟨fun _ _ => hp.symm _ _,fun _ => hp.diag _⟩

end
end PhaseTwo.ManuscriptLate.SpinComparison
