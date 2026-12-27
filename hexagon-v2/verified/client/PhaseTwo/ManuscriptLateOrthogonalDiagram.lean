import PhaseTwo.ManuscriptLateOrthogonalEnds
import PhaseTwo.ManuscriptLateExceptional

/-! # Theorem 12.6, reading vector weights from the Cartan matrix

Use bijective simple-coroot coordinates on the simply connected cover.
The argument only uses the based Cartan table of the given flag.
-/
namespace PhaseTwo.ManuscriptLate.Orthogonal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] {n : ℕ}
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data}
open CharTwo.PhaseTwo.AC
open CharTwo.Symbol CharTwo.Highest CharTwo.AstraSprint.Lines
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
variable {lam α : F.P} {p : d.RootGroups}
open CharTwo.DegreeTable
variable {T : CartanSystem n} [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem chain (hn : 3 ≤ n) (ht : HasType d T) (hc : Function.Bijective (restriction d))
    (E : Fin n → Fin n → ℤ)
    (htop : ∀ i, E i (first hn) = if first hn = i then 1 else 0)
    (hr : ∀ i j : Fin n, i.val+1 = j.val → ∀ k, T.C i k = E k i - E k j)
    (hp : ∀ i j : Fin n, i.val+1 = j.val → ∀ l,
      E i l = (if l = i then 1 else 0) - (if l = j then 1 else 0)) :
    ∃ c : Chain d n, c.s = ht.simpleEquiv ∧
      ∀ i l, Lattice.pair (c.u l) (d.coroot (c.s i).val) = E i l := by
  choose u hu using fun l => hc.2 (fun t => E (ht.simpleEquiv.symm t) l)
  have h (i l) : Lattice.pair (u l) (d.coroot (ht.simpleEquiv i).val) = E i l := by
    exact (congrFun (hu l) (ht.simpleEquiv i)).trans
      (congrArg (fun j => E j l) (ht.simpleEquiv.symm_apply_apply i))
  refine ⟨⟨hn,ht.simpleEquiv,u,?_,?_,?_⟩,rfl,h⟩
  · intro a
    obtain ⟨i,rfl⟩ := ht.simpleEquiv.surjective a
    simp only [h,htop,Equiv.apply_eq_iff_eq]
  · intro i j hij
    apply hc.1
    funext a
    obtain ⟨k,rfl⟩ := ht.simpleEquiv.surjective a
    change Lattice.pair _ _ = Lattice.pair _ _
    rw [sub_pair,h,h,ht.cartan,hr i j hij]
  intro i j hij l
  rw [h,hp i j hij]

omit [IsAlgClosed K] in
theorem select (g : Fin n → ℤ) (i : Fin n) :
    (∑ k : Fin n, (if k.val = i.val then (1 : ℤ) else 0) * g k) = g i := by
  simp [Fin.val_inj]

omit [IsAlgClosed K] in
theorem diff (g : Fin n → ℤ) (i j : Fin n) (h : i.val+1 = j.val) :
    (∑ k : Fin n, ((if k.val = i.val then (1 : ℤ) else 0) -
      (if k.val = i.val+1 then 1 else 0)) * g k) = g i - g j := by
  simp only [h,sub_mul,Finset.sum_sub_distrib,select]

variable [CharP K 2] [Algebra.FiniteType K A]
open CharTwo.Extension.WeylInvolutions

theorem detected (red : G.Reductive) (ht : HasType d T) (h : Metric.OddRows T) :
    Metric.Detected d := by
  apply Metric.detected_simple red
  intro i
  obtain ⟨a,rfl⟩ := ht.simpleEquiv.surjective i
  obtain ⟨j,hj⟩ := h a
  refine ⟨ht.simpleEquiv j,?_⟩
  rw [cartan,ht.cartan,Int.even_iff]
  omega

end
end PhaseTwo.ManuscriptLate.Orthogonal
