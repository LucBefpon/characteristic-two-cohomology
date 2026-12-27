import PhaseTwo.ManuscriptLateBlocksRoot

/-! # Theorem 12.6, the subgroup generated on a subset of nodes

The point image of the derived Levi is exactly the subgroup generated
by parameters of either sign on the selected nodes. This description
does not depend on a choice of scalar for any root line.
-/
namespace PhaseTwo.ManuscriptLate.Blocks
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.PhaseTwo.AC CharTwo.Extension.Rigidity
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open PhaseTwo.DerivedCover PhaseTwo.Derived PhaseTwo.Rep
open CharTwo.Vertex CharTwo.AstraSprint.Levi
set_option autoImplicit false
set_option maxHeartbeats 990000
variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {L : AffineGroup K B} {M : AffineGroup K C}
    {ι : L.Hom G} {κ : M.Hom G} {F : G.Flag} {J : L.Flag} {d : F.Data} {e : J.Data}
    {i j : Node d}
open CharTwo.Extension.FaceData
variable {S U : Finset (Node d)} {u : J.P ≃ₗ[ℤ] F.P} {μ : F.Y}

def generators (d : F.Data) (S : Finset (Node d)) : Set (G.Point K) :=
  {x | ∃ i ∈ S, ∃ a : F.P, (a = i.val ∨ a = -i.val) ∧ ∃ p : F.Parameter a, ∃ t : K, p.u t = x}

def piece (d : F.Data) (S : Finset (Node d)) := Subgroup.closure (generators d S)

theorem gen_mem (hi : i ∈ S) {a : F.P} (ha : a = i.val ∨ a = -i.val) (p : F.Parameter a) (t : K) :
    p.u t ∈ piece d S := Subgroup.subset_closure ⟨i,hi,a,ha,p,t,rfl⟩

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem generate (hs : Semisimple G) (d : F.Data) (S : Finset (Node d)) :
    piece d S ⊔ piece d Sᶜ = ⊤ := by
  let := hs.reductive.domain
  obtain ⟨rank,hd⟩ := root_structure K G hs.reductive F d
  apply top_unique
  rw [← hs.perfect,← simple_eq hs.reductive (rank.rootGroups hd)]
  apply (Subgroup.closure_le _).mpr
  have h (i : Node d) {a : F.P} (ha : a = i.val ∨ a = -i.val) (p : F.Parameter a) (t : K) :
      p.u t ∈ piece d S ⊔ piece d Sᶜ := by
    by_cases hi : i ∈ S
    · exact (show piece d S ≤ _ from le_sup_left) (gen_mem hi ha p t)
    exact (show piece d Sᶜ ≤ _ from le_sup_right) (gen_mem (Finset.mem_compl.mpr hi) ha p t)
  rintro _ ⟨a,ha,hsa,t,rfl|rfl⟩
  · exact h ⟨a,hsa⟩ (Or.inl rfl) _ t
  exact h ⟨a,hsa⟩ (Or.inr rfl) _ t

theorem face_range [Algebra.FiniteType K B] (red : G.Reductive) (rl : L.Reductive)
    (hf : LeviFace d ι e u μ) (hi : ι.ClosedImmersion)
    (hu : ∀ i : Node d, Lattice.pair i.val μ = 0 ↔ i ∈ S) :
    (_root_.commutator (L.Point K)).map ι.point = piece d S := by
  let := rl.domain
  obtain ⟨rank,hd⟩ := root_structure K L rl J e
  let p := rank.rootGroups hd
  have h : p.RootSpaces := rank.spaces hd
  have hS (j : Node e) : hf.node j ∈ S :=
    (hu _).mp ((hf.node_range _).mpr ⟨j,rfl⟩)
  apply le_antisymm
  · rw [← simple_eq rl p,Subgroup.map_le_iff_le_comap]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a,ha,hs,t,rfl|rfl⟩
    · exact gen_mem (hS ⟨a,hs⟩) (Or.inl rfl) (move hf.matches (p.root _ ha).plus rfl) t
    exact gen_mem (hS ⟨a,hs⟩) (Or.inr rfl) (move hf.matches (p.root _ ha).minus
      (map_neg u a)) t
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,hiS,a,ha,q,t,rfl⟩
  obtain ⟨j,rfl⟩ := (hf.node_range i).mp ((hu i).mpr hiS)
  let r := p.root _ (node_root j)
  rcases ha with rfl|rfl
  · obtain ⟨s,hs⟩ := lift_parameter red ((d.mem_signedRoots _).mpr (.inl (node_root _)))
      hf.matches hi q r.plus (h.plus_nonzero _) rfl t
    exact ⟨_,(root_mem r (node_root j) s).1,hs⟩
  have hn : -(hf.node j).val ∈ d.signedRoots :=
    (d.mem_signedRoots _).mpr (.inr (by rw [neg_neg]; exact node_root _))
  obtain ⟨s,hs⟩ := lift_parameter red hn hf.matches hi q r.minus (h.minus_nonzero _)
    (map_neg u _) t
  exact ⟨_,(root_mem r (node_root j) s).2,hs⟩

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem across (hs : d.RootSupport) (ht : SimpleSaturated d)
    (ho : ∀ i ∈ S, ∀ j ∈ Sᶜ, cartan d j i = 0) {x y : G.Point K}
    (hx : x ∈ piece d S) (hy : y ∈ piece d Sᶜ) : Commute x y := by
  induction hx using Subgroup.closure_induction with
  | one => exact Commute.one_left _
  | mul _ _ _ _ hx hx' => exact hx.mul_left hx'
  | inv _ _ hx => exact hx.inv_left
  | mem _ hx =>
    obtain ⟨i,hi,_,ha,p,t,rfl⟩ := hx
    induction hy using Subgroup.closure_induction with
    | one => exact Commute.one_right _
    | mul _ _ _ _ hy hy' => exact hy.mul_right hy'
    | inv _ _ hy => exact hy.inv_right
    | mem _ hy =>
      obtain ⟨j,hj,_,hb,q,s,rfl⟩ := hy
      exact separated (i := i) (j := j) hs ht (fun h => Finset.mem_compl.mp hj (h ▸ hi)) (ho i hi j hj) ha hb p q t s

end
end PhaseTwo.ManuscriptLate.Blocks
