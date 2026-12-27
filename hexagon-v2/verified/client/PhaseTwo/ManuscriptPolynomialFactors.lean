import PhaseTwo.ManuscriptPolynomialFactorsProduct
import PhaseTwo.ManuscriptPolynomialRankOne
import PhaseTwo.ManuscriptPolynomialLattice
import PhaseTwo.ManuscriptLateSpComponents

/-! # Polynomiality at the identity orbit, collecting isolated simple roots

A singleton component gives a rank-one symplectic group, hence SL₂.
The complementary factor inherits isolation through its Cartan entries.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPolynomial

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.PhaseTwo.AC PhaseTwo.Rep PhaseTwo.DerivedCover
open PhaseTwo.ManuscriptLate PhaseTwo.ManuscriptLate.Blocks
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {L : AffineGroup K B} {M : AffineGroup K C}

private theorem prepend (f : L.Isomorphism (SL2.group K))
    (u : (prodGroup L M).Isomorphism G) (r : ℕ)
    (h : IsProduct (prodGroup M (splitTorus K r))) :
    IsProduct (prodGroup G (splitTorus K r)) := by
  obtain ⟨s,n,⟨e⟩⟩ := h
  let t := splitTorus K r
  let v : t.Isomorphism t := ⟨Hom.id t,Hom.id t,rfl,rfl⟩
  exact ⟨s,n+1,⟨((Sp.prodIso u.reverse v).thenIso (Factors.assoc L M t)).thenIso
    (Sp.prodIso f e)⟩⟩

variable [CharP K 2] [IsAlgClosed K]

private theorem collect (r m : ℕ) :
    ∀ {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
      {F : G.Flag} (d : F.Data), Fintype.card (Node d) ≤ m → Semisimple G →
      SimplyConnected G → Isolated d → IsProduct (prodGroup G (splitTorus K r)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A _ _ _ G F d hm hs hc h
    by_cases hn : IsEmpty (Node d)
    · obtain ⟨e⟩ := Sp.rank_zero hs.reductive (ManuscriptNormal.coordinates hs hc d).1 hn
      let t := splitTorus K r
      let v : t.Isomorphism t := ⟨Hom.id t,Hom.id t,rfl,rfl⟩
      exact ⟨r,0,⟨(Sp.prodIso e v).thenIso (Factors.drop t)⟩⟩
    obtain ⟨i⟩ := not_isEmpty_iff.mp hn
    let S := [i].toFinset
    have ho : ∀ i ∈ S, ∀ j ∈ Sᶜ, cartan d j i = 0 := by
      intro a ha b hb
      exact h b a (fun he => Finset.mem_compl.mp hb (he.symm ▸ ha))
    obtain ⟨B,_,_,_,L,J,e,ι,⟨a⟩⟩ := exists_factor hs hc d S
    obtain ⟨C,_,_,_,M,T,b,κ,⟨k⟩⟩ := exists_factor hs hc d Sᶜ
    obtain ⟨u,_⟩ := factorization hs hc a k ho
    obtain ⟨f⟩ := Sp.factor_model (l := [i]) (by simp) (by simp) (.one i) a
    have hk : Fintype.card (Node b) < Fintype.card (Node d) :=
      Fintype.card_lt_of_injective_of_notMem k.node k.injective (b := i)
        (fun he => Finset.mem_compl.mp ((k.region i).mpr he) (by simp [S]))
    apply prepend (f.thenIso (rankOne K)) u r
    apply ih _ (lt_of_lt_of_le hk hm) b le_rfl k.semisimple k.simply
    intro a b hab
    rw [k.entry]
    exact h _ _ (k.injective.ne hab)

theorem factors [Algebra.FiniteType K A] (hs : Semisimple G) (hc : SimplyConnected G)
    {F : G.Flag} {d : F.Data} (h : Isolated d) (r : ℕ) :
    IsProduct (prodGroup G (splitTorus K r)) :=
  collect r _ d le_rfl hs hc h

end PhaseTwo.ManuscriptPolynomial
