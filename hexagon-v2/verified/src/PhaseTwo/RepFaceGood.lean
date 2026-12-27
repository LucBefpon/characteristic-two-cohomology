import PhaseTwo.RepFaceSplit

/-!
# The summand filtration on a face
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex CharTwo.Symbol
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open _root_.PhaseTwo.DefectGood _root_.PhaseTwo.Orbit
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {J : Finset F.P}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C}
    (u : Upper d J X) (e : Rows d J X) (r : Retract X Y)

variable (p : d.SectionData)

theorem comap_W (d : F.Data) (m : ℤ) : (d.W X.rep m).comap r.incl = d.W Y.rep m :=
  Submodule.ext fun _ => r.incl_level_iff

include u p e r in
theorem faceStage_chain (h : d.Expansion) (m : ℤ) :
    CharTwo.Chain (d.GoodStep Y) (d.W Y.rep (m-1)) (d.W Y.rep m) := by
  suffices hs : ∀ S ⊆ faceHeightRow h J m,
      CharTwo.Chain (d.GoodStep Y) (faceStage e r m ∅) (faceStage e r m S) by
    have ht := hs _ (Finset.Subset.refl _)
    rwa [faceStage,faceStage,e.empty,e.full,comap_W,comap_W] at ht
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => CharTwo.Chain.refl _
  | insert i S hi ih =>
    intro hs
    exact (ih (fun _ hj => hs (Finset.mem_insert_of_mem hj))).snoc
      (faceStage_step u e r p m S i hi (mem_faceHeightRow.mp (hs (Finset.mem_insert_self _ _))))

include u p e r in
theorem faceSummand_good (h : d.Expansion) : Nonempty (d.GoodFiltration Y) := by
  let L (n : ℕ) := d.W Y.rep ((n : ℤ)-1)
  have hl (n : ℕ) : CharTwo.Chain (d.GoodStep Y) (L n) (L (n+1)) := by
    dsimp only [L]
    rw [show (((n+1 : ℕ) : ℤ)-1) = n by omega]
    exact faceStage_chain u e r p h n
  obtain ⟨f,h₀,hf,hr⟩ := CharTwo.Chain.join L hl
    (fun _ => ⟨le_rfl,fun g _ hx => d.W_act Y hx g,Or.inl rfl⟩)
  have bot : f 0 = ⊥ := by
    rw [h₀]
    apply le_bot_iff.mp
    intro y hy
    have hh := r.incl_level (d := d) (m := (↑(0 : ℕ) : ℤ)-1) hy
    rw [Nat.cast_zero,zero_sub,e.bottom,Submodule.mem_bot] at hh
    exact (Submodule.mem_bot K).mpr (r.left_inv.injective (hh.trans (map_zero _).symm))
  have hs : ∀ n (g : G.Point K), ∀ x ∈ f n, Y.act g x ∈ f n := by
    intro n
    cases n with
    | zero =>
      rw [bot]
      exact fun _ _ hx => by rw [(Submodule.mem_bot K).mp hx,map_zero]; exact Submodule.zero_mem _
    | succ n => exact (hf n).2.choose
  refine ⟨⟨f,bot,monotone_nat_of_le_succ (fun n => (hf n).1),fun x => ?_,hs,
    fun n => (hf n).2.choose_spec⟩⟩
  obtain ⟨m,hm⟩ := d.W_exhaustive Y.rep x
  obtain ⟨j,hj⟩ := hr (m.toNat+1)
  exact ⟨j,hj ▸ (show x ∈ L (m.toNat+1) from d.W_mono Y.rep (by omega) hm)⟩


end PhaseTwo.Rep
