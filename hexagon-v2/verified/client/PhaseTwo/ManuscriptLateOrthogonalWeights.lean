import PhaseTwo.ManuscriptLateOrthogonalChain
import PhaseTwo.ManuscriptLateTypes

/-! # Theorem 12.6, separating the signed vector weights

On the chain, simple coroot pairings are consecutive differences.
Two signed unit vectors with equal consecutive differences agree
because n is at least three. The odd-row criterion rules out doubles.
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

def signAt (a : Slot n) (i : Fin n) : ℤ :=
  if a.1 = i then (if a.2 then 1 else -1) else 0

theorem outside (hn : 3 ≤ n) (a b : Fin n) : ∃ i, a ≠ i ∧ b ≠ i := by
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨1,by omega⟩
  let z : Fin n := ⟨2,by omega⟩
  by_contra! h
  have hx := h x
  have hy := h y
  have hz := h z
  simp only [x,y,z,ne_eq,Fin.ext_iff] at hx hy hz
  omega

namespace Chain
variable (c : Chain d n)

theorem signed_pair (a : Slot n) {i j : Fin n} (h : i.val+1 = j.val) :
    Lattice.pair (c.weight a) (d.coroot (c.s i).val) = signAt a i - signAt a j := by
  obtain ⟨l,_|_⟩ := a
  · change Lattice.pair (-c.u l) _ = _
    rw [neg_pair,c.eval i j h]
    simp only [signAt,Bool.false_eq_true,ite_false]
    split_ifs <;> omega
  exact c.eval i j h l

theorem injective : Function.Injective c.weight := by
  intro a b he
  have hc : ∀ i, signAt a i - signAt b i = signAt a (first c.size) - signAt b (first c.size) := by
    refine up_all (P := fun i => signAt a i - signAt b i = signAt a (first c.size) - signAt b (first c.size)) c.size ?_ ?_
    · rfl
    intro i j hij hi
    have h := c.signed_pair a hij
    rw [he,c.signed_pair b hij] at h
    omega
  obtain ⟨k,hk,hk'⟩ := outside c.size a.1 b.1
  have h0 := hc k
  rw [signAt,ite_eq_right hk,signAt,ite_eq_right hk',sub_zero] at h0
  have hh (i) : signAt a i = signAt b i := sub_eq_zero.mp ((hc i).trans h0.symm)
  obtain ⟨i,s⟩ := a
  obtain ⟨j,t⟩ := b
  have he' := hh i
  by_cases hji : j = i
  · subst j
    cases s <;> cases t <;> simp [signAt] at he' ⊢
  cases s <;> simp [signAt,hji] at he'

theorem twice (a : Slot n) : -c.weight a + -c.weight a ≠ 0 := by
  intro h
  have hz : c.weight a = 0 := by
    funext i
    have hh := congrFun h i
    simp only [Pi.add_apply,Pi.neg_apply,Pi.zero_apply] at hh
    change c.weight a i = 0
    omega
  obtain ⟨i,_|_⟩ := a
  · exact c.nonzero i (neg_eq_zero.mp hz)
  exact c.nonzero i hz

theorem no_double (hd : Metric.Detected d) (a : Slot n) : -c.weight a + -c.weight a ∉ d.signedRoots := by
  intro h
  rcases (d.mem_signedRoots _).mp h with h|h
  · apply hd _ h
    intro i
    rw [add_pair]
    exact Even.add_self _
  apply hd _ h
  intro i
  rw [neg_pair,add_pair]
  exact (Even.add_self _).neg

end Chain
end
end PhaseTwo.ManuscriptLate.Orthogonal
