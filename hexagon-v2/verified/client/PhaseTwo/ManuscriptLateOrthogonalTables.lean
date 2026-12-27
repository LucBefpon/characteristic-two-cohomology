import PhaseTwo.ManuscriptLateOrthogonalDiagram

/-! # Theorem 12.6, the B and D tables in every rank at least three -/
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


theorem chainB (hn : 3 ≤ n) (ht : HasType d (typeB n))
    (hc : Function.Bijective (restriction d)) : ∃ c : Chain d n, c.EndB := by
  have top (i : Fin n) : corootEmbedB n i (first hn) = if first hn = i then 1 else 0 := by
    have hz : (first hn).val = 0 := rfl
    simp only [corootEmbedB,Fin.ext_iff]
    split
    · rw [ite_eq_right (by omega : ¬ (first hn).val = i.val+1),sub_zero]
    rw [ite_eq_right (by omega : ¬ (first hn).val = n-1),ite_eq_right (by omega : ¬ (first hn).val = i.val)]
  have hr (i j : Fin n) (hij : i.val+1 = j.val) (k : Fin n) :
      (typeB n).C i k = corootEmbedB n k i - corootEmbedB n k j := by
    change cartanB n i k = _
    simp only [cartanB,embedB,ite_eq_left (by omega : i.val+1 < n)]
    exact diff _ _ _ hij
  have hp (i j : Fin n) (hij : i.val+1 = j.val) (l : Fin n) :
      corootEmbedB n i l = (if l = i then 1 else 0) - (if l = j then 1 else 0) := by
    simp only [corootEmbedB,ite_eq_left j.isLt,Fin.ext_iff,hij]
  obtain ⟨c,hs,he⟩ := chain hn ht hc _ top hr hp
  refine ⟨c,?_,?_⟩
  · apply hc.1
    funext a
    obtain ⟨i,rfl⟩ := c.s.surjective a
    change Lattice.pair _ _ = Lattice.pair (c.u _) _
    rw [he,hs,ht.cartan]
    change cartanB n (last hn) i = _
    simp only [cartanB,embedB,ite_eq_right (by simp only [last]; omega :
      ¬ (last hn).val+1 < n)]
    exact select _ (last hn)
  intro l
  rw [he]
  simp only [corootEmbedB,last,Fin.ext_iff]
  split_ifs <;> omega

theorem chainD (hn : 3 ≤ n) (ht : HasType d (typeD n hn))
    (hc : Function.Bijective (restriction d)) : ∃ c : Chain d n, c.EndD := by
  have top (i : Fin n) : embedD n i (first hn) = if first hn = i then 1 else 0 := by
    have hz : (first hn).val = 0 := rfl
    simp only [embedD,Fin.ext_iff]
    split
    · rw [ite_eq_right (by omega : ¬ (first hn).val = i.val+1),sub_zero]
    rw [ite_eq_right (by omega : ¬ (first hn).val = n-2),ite_eq_right (by omega : ¬ (first hn).val = n-1),
      ite_eq_right (by omega : ¬ (first hn).val = i.val),add_zero]
  have hr (i j : Fin n) (hij : i.val+1 = j.val) (k : Fin n) :
      (typeD n hn).C i k = embedD n k i - embedD n k j := by
    change cartanD n i k = _
    have he (l) : embedD n i l =
        (if l.val = i.val then 1 else 0) - (if l.val = i.val+1 then 1 else 0) := by
      rw [embedD,ite_eq_left (by omega : i.val+1 < n)]
    simp only [cartanD,he]
    exact diff _ _ _ hij
  have hp (i j : Fin n) (hij : i.val+1 = j.val) (l : Fin n) :
      embedD n i l = (if l = i then 1 else 0) - (if l = j then 1 else 0) := by
    simp only [embedD,ite_eq_left j.isLt,Fin.ext_iff,hij]
  obtain ⟨c,hs,he⟩ := chain hn ht hc _ top hr hp
  refine ⟨c,?_,?_⟩
  · apply hc.1
    funext a
    obtain ⟨i,rfl⟩ := c.s.surjective a
    change Lattice.pair _ _ = Lattice.pair (_ + _) _
    rw [add_pair,he,he,hs,ht.cartan]
    change cartanD n (last hn) i = _
    have hr' (k : Fin n) : embedD n (last hn) k =
        (if k.val = n-2 then 1 else 0) + (if k.val = n-1 then 1 else 0) := by
      rw [embedD,ite_eq_right (by simp only [last]; omega : ¬ (last hn).val+1 < n)]
    simp only [cartanD,hr',add_mul,Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (select _ (prev hn)) (select _ (last hn))
  intro l
  rw [he]
  simp only [embedD,last,prev,Fin.ext_iff]
  split_ifs <;> omega

end
end PhaseTwo.ManuscriptLate.Orthogonal
