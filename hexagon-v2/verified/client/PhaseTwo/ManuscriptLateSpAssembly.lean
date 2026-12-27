import PhaseTwo.ManuscriptLateSpRules

/-! # Theorem 12.6, regular symplectic action of a C component

The elementary transformations and all torus characters are tracked
inside a single action on the sections constructed above.
-/
namespace PhaseTwo.ManuscriptLate.Sp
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
open Orthogonal (Slot Space Model vec mate e f)
variable {lam α : F.P} {p : d.RootGroups}
open Orthogonal

def Acts (M : Model G n) (T : Space n K → Space n K) : Prop :=
  ∃ g : G.Point K, ∀ x, M.op g x = T x

def Available (M : Model G n) (v : Space n K) : Prop := ∀ t, Acts M (trans v t)

structure Elementary (M : Model G n) (hn : 0 < n) : Prop where
  lastF : Available M (vec K (f (finalIndex hn)))
  lastE : Available M (vec K (e (finalIndex hn)))
  forward : ∀ i j : Fin n, i.val+1 = j.val → ∀ t, Acts M (exchange (f i) (f j) t)
  reverse : ∀ i j : Fin n, i.val+1 = j.val → ∀ t, Acts M (exchange (f j) (f i) t)

namespace Chain
variable (c : Chain d n)
variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A] {x y : Fin n → A}

theorem fixed (red : G.Reductive) (hx : c.Upper p x) (hy : c.Lower p y)
    (a : Slot n) {i : Fin n} (he : Lattice.pair (c.u a.1) (d.coroot (c.s i).val) = 0) :
    Neutral (rootAt p (c.s i)) (pick x y a) := by
  obtain ⟨j,_|_⟩ := a
  · exact (hy.extreme j).fixed red _ (node_root _) (by rw [neg_pair,he,neg_zero])
  exact (hx.extreme j).fixed red _ (node_root _) he

theorem along (red : G.Reductive) (hx : c.Upper p x) (hy : c.Lower p y)
    {i j : Fin n} (h : i.val+1 = j.val) (t : K) :
    PairRule ((rootAt p (c.s i)).plus.u t) (pick x y) (f i) (f j) t ∧
    PairRule ((rootAt p (c.s i)).minus.u t) (pick x y) (f j) (f i) t := by
  refine coupled (fun he => (by omega : i ≠ j) (congrArg Prod.fst he))
    (by simp [mate_f,Orthogonal.e,Orthogonal.f]) (hx.edge i j h) (hy.edge i j h) ?_ t
  intro a hf hg he hh
  have hi := outside_pair hf he
  have hj := outside_pair hg hh
  exact c.fixed red hx hy _ (by rw [c.eval,delta]; split_ifs <;> omega)

theorem model (red : G.Reductive) (p : d.RootGroups) :
    ∃ M : Model G n, Elementary M c.size ∧
      ∀ t i, M.op (F.T.τ t) (vec K (f i)) = (character (c.u i) t : K) • vec K (f i) := by
  obtain ⟨x,y,hx,hy,ht⟩ := c.strings red p
  let z := pick x y
  let l := finalIndex c.size
  have he : ∀ a : Slot n, Extreme d c.highest (c.weight a) (z a) := by
    rintro ⟨i,_|_⟩
    · exact hy.extreme i
    exact hx.extreme i
  have hz : ∀ a : Slot n, z a ≠ 0 := by
    rintro ⟨i,_|_⟩
    · exact hy.ne i
    exact hx.ne i
  have hs (t : K) :
      SingleRule ((rootAt p (c.s l)).plus.u t) z (f l) t ∧
      SingleRule ((rootAt p (c.s l)).minus.u t) z (e l) t := by
    refine singles (z := z) (a := f l) ht ?_ t
    intro a hf he
    have hn := outside_pair hf he
    have hl : l.val = n-1 := rfl
    exact c.fixed red hx hy _ (by rw [c.eval,delta,ite_eq_right (fun h => hn (Fin.ext h)),
      ite_eq_right (by omega : l.val + 1 ≠ a.1.val),sub_zero])
  have hi := independent c.injective (fun i => (he i).eig) hz
  have hG : ∀ g : G.Point K, Carries z g := by
    apply by_simple red p _ (carries_one G z)
    · intro t g hg
      refine Carries.mul (carries_torus (fun i => (he i).scale t) ?_) hg
      intro i
      rw [c.positive,c.negative,character_neg]
      exact (character (c.u i) t).inv_val
    intro a t g hg
    obtain ⟨i,rfl⟩ := c.s.surjective a
    by_cases hij : i.val+1 < n
    · let j : Fin n := ⟨_,hij⟩
      have h := c.along red hx hy (i := i) (j := j) rfl t
      have hne : f i ≠ f j := fun h => (show i ≠ j by have : i.val+1 = j.val := rfl; omega) (congrArg Prod.fst h)
      exact ⟨(paired hne h.1).mul hg,(paired hne.symm h.2).mul hg⟩
    rw [show i = l by apply Fin.ext; unfold l finalIndex; dsimp; omega]
    exact ⟨(single (hs t).1).mul hg,(single (hs t).2).mul hg⟩
  obtain ⟨M,hM⟩ := model_of_sections hi hG
  refine ⟨M,⟨?_,?_,?_,?_⟩,?_⟩
  · intro t
    exact ⟨_,fun v => hi ((hM _ _).symm.trans (single_action (hs t).1 v))⟩
  · intro t
    exact ⟨_,fun v => hi ((hM _ _).symm.trans (single_action (hs t).2 v))⟩
  · intro i j hij t
    exact ⟨_,fun v => hi ((hM _ _).symm.trans (pair_action (c.along red hx hy hij t).1 v))⟩
  · intro i j hij t
    exact ⟨_,fun v => hi ((hM _ _).symm.trans (pair_action (c.along red hx hy hij t).2 v))⟩
  intro t i
  apply hi
  rw [← hM,embed_vec,(he _).scale,map_smul,embed_vec,c.positive]

end Chain
end
end PhaseTwo.ManuscriptLate.Sp
