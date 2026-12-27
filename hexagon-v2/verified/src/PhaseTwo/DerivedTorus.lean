import PhaseTwo.DerivedReductive
import PhaseTwo.DerivedMinor
import PhaseTwo.DerivedSmith

/-!
# The derived torus and closedness of the abstract commutator group
-/
namespace PhaseTwo.Derived
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC CharTwo.Symbol
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {a b : F.P} {p : d.RootGroups}

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem coroot_word {S : Subgroup (G.Point K)} (r : d.Root a)
    (hp : ∀ t, r.plus.u t ∈ S) (hm : ∀ t, r.minus.u t ∈ S) (z : Kˣ) :
    F.T.τ (cocharacter (d.coroot a) z) ∈ S := by
  have hn : r.n ∈ S := by
    rw [r.representative]
    exact S.mul_mem (S.mul_mem (hp _) (hm _)) (hp _)
  have h := hm z
  rw [r.gauss] at h
  exact (S.mul_mem_cancel_left (S.mul_mem (hp _) hn)).mp
    ((S.mul_mem_cancel_right (hp _)).mp h)

omit [Algebra.FiniteType K A] in
theorem coroot_mem (r : d.Root a) (ha : a ∈ d.roots) (z : Kˣ) :
    F.T.τ (cocharacter (d.coroot a) z) ∈ _root_.commutator (G.Point K) :=
  coroot_word r (fun s => (root_mem r ha s).1) (fun s => (root_mem r ha s).2) z

theorem sc_mem (red : G.Reductive) (d : F.Data) (z : Node d → Kˣ) :
    scTorusMap d K z ∈ _root_.commutator (G.Point K) := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let p := rank.rootGroups hd
  have ht : corootProduct d K z = ∏ i : Node d, cocharacter (d.coroot i.val) (z i) := by
    funext j
    rw [Finset.prod_apply]
    rfl
  rw [scTorusMap,MonoidHom.comp_apply,F.T.splitMap_ground,ht]
  apply Subgroup.prod_mem ((_root_.commutator (G.Point K)).comap F.T.τ)
  intro i _
  exact coroot_mem (p.root _ (node_root i)) (node_root i) _

theorem derived_torus (red : G.Reductive) (d : F.Data) :
    ((Hull.incl (_root_.commutator (G.Point K))).point (R := K)).range ⊓
      F.T.τ.range = (scTorusMap d K).range := by
  obtain ⟨rank,_⟩ := root_structure K G red F d
  apply le_antisymm
  · rintro _ ⟨hx,⟨t,rfl⟩⟩
    obtain ⟨z,hz⟩ := solve_torus rank.support t (torus_kernel red d hx)
    exact ⟨z,by rw [scTorusMap,MonoidHom.comp_apply,F.T.splitMap_ground,hz]⟩
  rintro _ ⟨z,rfl⟩
  constructor
  · change scTorusMap d K z ∈ (Hull.embed _).range
    rw [Hull.embed_range]
    exact Hull.le _ (sc_mem red d z)
  exact ⟨_,by rw [scTorusMap,MonoidHom.comp_apply,F.T.splitMap_ground]⟩

theorem derived_range (red : G.Reductive) :
    ((Hull.incl (_root_.commutator (G.Point K))).point (R := K)).range =
      _root_.commutator (G.Point K) := by
  let := red.domain
  let H := _root_.commutator (G.Point K)
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  have ht : F.T.τ.range ⊔ H = ⊤ := by
    rw [show H = simpleGroup (rank.rootGroups hd) from (simple_eq red _).symm,torus_generate red]
  have he : H ≤ (Hull.embed H).range := by rw [Hull.embed_range]; exact Hull.le _
  refine le_antisymm ?_ he
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
    (show x ∈ F.T.τ.range ⊔ H by rw [ht]; exact Subgroup.mem_top _)
  have hy' : y ∈ (Hull.embed H).range :=
    ((Hull.embed H).range.mul_mem_cancel_right (he hz)).mp hx
  obtain ⟨t,rfl⟩ := show y ∈ (scTorusMap d K).range by
    rw [← derived_torus red d]
    exact ⟨hy',hy⟩
  exact H.mul_mem (sc_mem red d t) hz

theorem derived_closed (red : G.Reductive) :
    G.Closed (_root_.commutator (G.Point K) : Set (G.Point K)) := by
  rw [← derived_range red]
  exact Hull.embed_closed _

end
end PhaseTwo.Derived
