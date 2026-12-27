import PhaseTwo.ACDetection
import Extension.FaceData

/-!
# Simple coroot coordinates in an arbitrary root datum

The invariant positive form proves independence of the simple coroots with no
assumption on the central lattice. A simultaneous height induction writes each
positive root and its coroot as nonnegative sums, with the same support.
-/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge

abbrev Node (d : F.Data) := ↥(simpleRoots d.roots)

def cartan (d : F.Data) (i j : Node d) : ℤ := Lattice.pair i.val (d.coroot j.val)

def rootSum (d : F.Data) (u : Node d → ℤ) : F.P := ∑ i, u i • i.val

def coSum (d : F.Data) (u : Node d → ℤ) : F.Y := ∑ i, u i • d.coroot i.val

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem node_root (i : Node d) : i.val ∈ d.roots := (mem_simpleRoots.mp i.property).1

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem cartan_diag (i : Node d) : cartan d i i = 2 := (d.reflection _ (node_root i)).1

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem cartan_other (hs : d.RootSupport) {i j : Node d} (h : i ≠ j) :
    cartan d i j ≤ 0 :=
  hs.subsystem.simple_obtuse j.property i.property (fun he => h (Subtype.ext he.symm))

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem cartan_zero (i j : Node d) : cartan d i j = 0 ↔ cartan d j i = 0 :=
  d.pair_zero_iff (node_root i) (node_root j)

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem pair_ext {x y : F.Y} (h : ∀ z : F.P, Lattice.pair z x = Lattice.pair z y) :
    x = y := by
  funext i
  have he := h (Pi.single i 1)
  simp only [Lattice.pair,Pi.single_apply,ite_mul,one_mul,zero_mul] at he
  simpa using he

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem pair_coSum (x : F.P) (u : Node d → ℤ) :
    Lattice.pair x (coSum d u) = ∑ i, u i * Lattice.pair x (d.coroot i.val) := by
  rw [coSum,pair_sum]
  exact Finset.sum_congr rfl fun _ _ => pair_smul _ _ _

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem coSum_add (u v : Node d → ℤ) :
    coSum d (u+v) = coSum d u + coSum d v := by
  simp only [coSum,Pi.add_apply,add_smul,Finset.sum_add_distrib]

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem coSum_sub (u v : Node d → ℤ) :
    coSum d (u-v) = coSum d u - coSum d v := by
  simp only [coSum,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem coSum_smul (n : ℤ) (u : Node d → ℤ) :
    coSum d (n • u) = n • coSum d u := by
  simp only [coSum,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem coSum_single (i : Node d) (n : ℤ) :
    coSum d (Pi.single i n) = n • d.coroot i.val := by
  rw [coSum,Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,zero_smul]
  · exact fun h => (h (Finset.mem_univ i)).elim

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem rootSum_single (i : Node d) (n : ℤ) :
    rootSum d (Pi.single i n) = n • i.val := by
  rw [rootSum,Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,zero_smul]
  · exact fun h => (h (Finset.mem_univ i)).elim

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem rootSum_eq_zero (hs : d.RootSupport) {u : Node d → ℤ} (hu : rootSum d u = 0) :
    ∀ i : Node d, u i = 0 :=
  (Fintype.linearIndependent_iff.mp (simpleRoots_linearIndependent hs)) u hu

omit [CharP K 2] [Algebra.FiniteType K A] in
/-- The Cartan matrix of every principal subsystem has trivial integral kernel. -/
theorem cartan_nondegenerate (hs : d.RootSupport) {u : Node d → ℤ}
    (hu : ∀ i : Node d, u i ≠ 0 → Lattice.pair i.val (coSum d u) = 0) :
    ∀ i : Node d, u i = 0 := by
  let len : Node d → ℤ := fun i => d.metric i.val i.val
  let w : Node d → ℤ := fun i => ∏ j ∈ Finset.univ.erase i, len j
  let m : ℤ := ∏ j, len j
  have hw (i : Node d) : w i * len i = m :=
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have hp (i : Node d) : 0 < w i := Finset.prod_pos fun j _ =>
    d.metric_pos ((d.positive _).mp (node_root j)).1
  let z := rootSum d (fun i => u i * w i)
  have hz : Lattice.pair z (coSum d u) = 0 := by
    unfold z rootSum
    rw [sum_pair]
    apply Finset.sum_eq_zero
    intro i _
    rw [smul_pair]
    change u i * w i * _ = 0
    by_cases he : u i = 0
    · rw [he,zero_mul,zero_mul]
    rw [hu i he,mul_zero]
  have he : 2 * d.metric z z = m * Lattice.pair z (coSum d u) := by
    have hm : d.metric z z = ∑ i : Node d, d.metric ((u i * w i) • i.val) z :=
      metric_sum_left _ (fun i : Node d => (u i * w i) • i.val) z
    rw [hm,Finset.mul_sum,pair_coSum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [metric_smul,d.metric_symm i.val z,← hw i]
    have h := d.metric_pair (node_root i) z
    change Lattice.pair z _ * len i = _ at h
    rw [show 2 * (u i * w i * d.metric z i.val) =
      (u i * w i) * (2 * d.metric z i.val) by ring, ← h]
    ring
  rw [hz,mul_zero] at he
  have hz' : z = 0 := by
    by_contra hh
    have := d.metric_pos hh
    omega
  intro i
  exact (mul_eq_zero.mp (rootSum_eq_zero hs hz' i)).resolve_right (hp i).ne'

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem coSum_injective (hs : d.RootSupport) : Function.Injective (coSum d) := by
  intro u v he
  have hz : coSum d (u-v) = 0 := by rw [coSum_sub,he,sub_self]
  funext i
  exact sub_eq_zero.mp (cartan_nondegenerate hs (u := u-v)
    (fun j _ => by rw [hz,pair_zero]) i)

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem coroot_reflection (ha : a ∈ d.roots) (hb : b ∈ d.roots)
    (hab : d.rootReflection a b ∈ d.roots) :
    d.coroot (d.rootReflection a b) =
      d.coroot b - Lattice.pair a (d.coroot b) • d.coroot a := by
  apply pair_ext (F := F)
  intro z
  rw [pair_coroot_reflection ha hb hab, pair_sub, pair_smul]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem root_coords (hs : d.RootSupport) (hd : d.NoDouble) (ha : a ∈ d.roots) :
    ∃ u v : Node d → ℤ, rootSum d u = a ∧ coSum d v = d.coroot a ∧
      (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧ (∀ i, u i = 0 ↔ v i = 0) := by
  suffices h : ∀ (n : ℕ) (x : F.P), x ∈ d.roots → d.height x ≤ n →
      ∃ u v : Node d → ℤ, rootSum d u = x ∧ coSum d v = d.coroot x ∧
        (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧ (∀ i, u i = 0 ↔ v i = 0) from
    h (d.height a).toNat a ha (by omega)
  intro n
  induction n with
  | zero =>
    intro x hx hn
    have := hs.positive x hx
    omega
  | succ n ih =>
    intro x hx hn
    by_cases hsx : x ∈ simpleRoots d.roots
    · let i : Node d := ⟨x,hsx⟩
      refine ⟨Pi.single i 1,Pi.single i 1,?_,?_,?_,?_,fun _ => Iff.rfl⟩
      · rw [rootSum_single,one_smul]
      · rw [coSum_single,one_smul]
      · intro j; simp only [Pi.single_apply]; split <;> omega
      · intro j; simp only [Pi.single_apply]; split <;> omega
    obtain ⟨b,hb,hr,hlt⟩ := LeviCheck.Position.shorter hs hd hx hsx
    let j : Node d := ⟨b,hb⟩
    have hb' := (mem_simpleRoots.mp hb).1
    let m := Lattice.pair x (d.coroot b)
    let l := Lattice.pair b (d.coroot x)
    have hm : 0 < m := by
      rw [reflection_apply,height,height,sub_pair,smul_pair] at hlt
      have ht := hs.positive b hb'
      exact pos_of_mul_pos_left (show 0 < m * d.height b from by
        change 0 < Lattice.pair x (d.coroot b) * Lattice.pair b d.twiceRho
        omega) ht.le
    have hl : 0 < l := (d.pair_positive_iff hx hb').mp hm
    obtain ⟨u,v,hu,hv,hup,hvp,he⟩ := ih _ hr (by omega)
    refine ⟨u + Pi.single j m, v + Pi.single j l,?_,?_,?_,?_,?_⟩
    · have hadd (u v : Node d → ℤ) : rootSum d (u+v) = rootSum d u + rootSum d v := by
        simp only [rootSum,Pi.add_apply,add_smul,Finset.sum_add_distrib]
      rw [hadd,hu,reflection_apply,rootSum_single]
      exact sub_add_cancel _ _
    · rw [coSum_add,hv,coroot_reflection hb' hx hr,coSum_single]
      exact sub_add_cancel _ _
    · intro i; rw [Pi.add_apply]; exact add_nonneg (hup _) (by rw [Pi.single_apply]; split <;> omega)
    · intro i; rw [Pi.add_apply]; exact add_nonneg (hvp _) (by rw [Pi.single_apply]; split <;> omega)
    · intro i
      by_cases hij : i = j
      · subst i
        rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_same]
        have h1 := hup j
        have h2 := hvp j
        omega
      simp only [Pi.add_apply,Pi.single_eq_of_ne hij,add_zero,he]

end
end CharTwo.PhaseTwo.AC
