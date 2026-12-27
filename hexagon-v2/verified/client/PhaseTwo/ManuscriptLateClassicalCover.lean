import PhaseTwo.ManuscriptLateClassicalSource
import PhaseTwo.ManuscriptLateConeDescent
import PhaseTwo.SemisimpleCover

/-! # Corollary 12.5, semisimple groups of types A and C

Transport the Cartan rows through the character map, without assuming
étaleness of the covering isogeny. Normality and Gorensteinness then
descend along the nullcone torsor.
-/
namespace PhaseTwo.ManuscriptLate.Classical
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.DerivedCover CharTwo.Vertex CharTwo.PhaseTwo.AC
set_option autoImplicit false
set_option maxHeartbeats 950000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {L : AffineGroup K B} {π : L.Hom G}
    {F : G.Flag} {J : L.Flag} {d : F.Data} {e : J.Data}
    [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem cartan_transport (w : F.P →ₗ[ℤ] J.P)
    (hr : d.roots.image w = e.roots)
    (hi : ∀ a ∈ d.roots, ∀ b ∈ d.roots, w a = w b → a = b)
    (hs : ∀ a ∈ d.roots, ∀ b ∈ d.roots, ∀ c ∈ d.roots, w b + w c = w a → b + c = a)
    (hp : ∀ a, ∀ b ∈ d.roots, Lattice.pair a (d.coroot b) =
      Lattice.pair (w a) (e.coroot (w b))) :
    ∃ g : Node d ≃ Node e, ∀ i j, cartan d i j = cartan e (g i) (g j) := by
  have hroot (a) (ha : a ∈ d.roots) : w a ∈ e.roots := by
    rw [← hr]
    exact Finset.mem_image_of_mem w ha
  have hsimp (a) (ha : a ∈ simpleRoots d.roots) : w a ∈ simpleRoots e.roots := by
    obtain ⟨ha,h⟩ := mem_simpleRoots.mp ha
    refine mem_simpleRoots.mpr ⟨hroot a ha,fun x hx y hy hu => ?_⟩
    rw [← hr] at hx hy
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hy
    exact h b hb c hc (hs a ha b hb c hc hu)
  let f : Node d → Node e := fun i => ⟨w i.val,hsimp _ i.property⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j hij => Subtype.ext (hi _ (node_root i) _ (node_root j)
      (congrArg Subtype.val hij)),fun j => ?_⟩
    have hj : j.val ∈ d.roots.image w := by rw [hr]; exact node_root j
    obtain ⟨a,ha,ha'⟩ := Finset.mem_image.mp hj
    have hu : a ∈ simpleRoots d.roots := by
      refine mem_simpleRoots.mpr ⟨ha,fun b hb c hc h => ?_⟩
      exact (mem_simpleRoots.mp j.property).2 _ (hroot b hb) _ (hroot c hc)
        (by rw [← map_add,h,ha'])
    exact ⟨⟨a,hu⟩,Subtype.ext ha'⟩
  let g := Equiv.ofBijective f hf
  have hc (i j : Node d) : cartan d i j = cartan e (g i) (g j) := hp _ _ (node_root j)
  exact ⟨g,hc⟩

theorem transport (hd : d.RootSupport) (he : e.RootSupport) (w : F.P →ₗ[ℤ] J.P)
    (hr : d.roots.image w = e.roots)
    (hi : ∀ a ∈ d.roots, ∀ b ∈ d.roots, w a = w b → a = b)
    (hs : ∀ a ∈ d.roots, ∀ b ∈ d.roots, ∀ c ∈ d.roots, w b + w c = w a → b + c = a)
    (hp : ∀ a, ∀ b ∈ d.roots, Lattice.pair a (d.coroot b) =
      Lattice.pair (w a) (e.coroot (w b))) (h : TypeAC d) : TypeAC e := by
  obtain ⟨g,hc⟩ := cartan_transport (d := d) (e := e) w hr hi hs hp
  have ho (i j : Node d) : off d i j = off e (g i) (g j) := by
    simp only [off,← hc,g.injective.eq_iff]
  apply (rowBound_iff_typeAC he).mp
  intro j
  obtain ⟨i,rfl⟩ := g.surjective j
  rw [← Equiv.sum_comp g (off e (g i))]
  exact (Finset.sum_congr rfl fun k _ => (ho i k).symm).trans_le (h.rowBound hd i)

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem cover_type (red : G.Reductive) (rh : L.Reductive) (hπ : CentralIsogeny π)
    (hd : TypeAC d) : TypeACOnly L := by
  intro J e
  obtain ⟨b⟩ := (hπ.pushFlag rh red J).data_exists red
  have hi := hπ.characterPull_injective rh red J
  apply transport (root_structure K G red _ b).1.support (root_structure K L rh J e).1.support
    (hπ.characterPull rh red J) (hπ.roots_image_eq rh red e b)
    (fun _ _ _ _ h => hi h) (fun _ _ _ _ _ _ h => hi (by rw [map_add,h]))
  · exact fun a _ hb => hπ.pair_push rh red e b hb (hπ.root_pull rh red e b hb) a
  exact (DRefine.type_independent red d b).mp hd

theorem semisimple (hs : Semisimple G) (hd : TypeAC d) :
    IsIntegrallyClosed G.Cone ∧ Gorenstein G.Cone := by
  obtain ⟨B,_,_,_,L,π,hπ⟩ := hs.exists_geometric
  have hL := (semisimple_isogeny_iff hs.reductive hπ.reductive hπ.isogeny).mpr hs
  obtain ⟨J⟩ := flag_existence K L hπ.reductive
  obtain ⟨e⟩ := J.data_exists hπ.reductive
  exact ConeDescent.through_cover hL hπ.simply hs.reductive hπ.isogeny
    (source hL hπ.simply (cover_type hs.reductive hπ.reductive hπ.isogeny hd J e))

end
end PhaseTwo.ManuscriptLate.Classical
