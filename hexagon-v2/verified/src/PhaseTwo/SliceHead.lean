import PhaseTwo.SliceFirst
import PhaseTwo.RepCascadeImage

/-!
# Extracting the first step of the moving Levi cascade
-/
namespace PhaseTwo.Slice
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Span _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Interval
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w v : F.P ≃ₗ[ℤ] F.P} {a b c : F.P} {n y : G.Point K}
open CharTwo.Extension.OrbitGeometry
variable {L : AffineGroup K B} {D : L.Flag} {dL : D.Data}
    {ι : L.Hom G} {e : D.P ≃ₗ[ℤ] F.P}

theorem height_above (hs : d.PositiveHeights) (b : RootPosition d ι dL e w)
    {t : D.P} (h : t ∈ AddSubmonoid.closure (dL.roots : Set D.P)) :
    t = 0 ∨ 0 < d.height (e t) := by
  induction h using AddSubmonoid.closure_induction with
  | mem _ ht => exact .inr (hs _ ((b.positive _).mp ht).1)
  | zero => exact .inl rfl
  | add t u _ _ ht hu =>
    rcases ht with rfl|ht
    · simpa only [zero_add] using hu
    rcases hu with rfl|hu
    · exact .inr (by rw [add_zero];exact ht)
    exact .inr (by rw [map_add,height,add_pair];exact add_pos ht hu)

theorem First.highest (z : First d w a) (hs : d.PositiveHeights)
    (b : RootPosition d ι dL e w) : Highest dL.roots (e.symm a) := by
  refine ⟨(b.positive _).mpr (by rw [e.apply_symm_apply];exact ⟨z.root,z.neg⟩),?_⟩
  intro c hc h
  rcases height_above hs b h with h'|h'
  · exact sub_eq_zero.mp h'
  obtain ⟨hr,hn⟩ := (b.positive _).mp hc
  rw [map_sub,e.apply_symm_apply,height,sub_pair] at h'
  exact ((sub_pos.mp h').not_ge (z.maximal _ hr hn)).elim

theorem moving_nonempty [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B]
    (redL : L.Reductive) (b : RootPosition d ι dL e w) (r : dL.CascadeParameters)
    (hne : ι.point r.n ≠ 1) : ∃ a, First d w a := by
  have h : dL.roots ≠ ∅ := by
    intro h
    have he := (r.formulas redL).torus h
    exact hne (by rw [he.1,map_one])
  obtain ⟨c,hc⟩ := Finset.nonempty_iff_ne_empty.mpr h
  obtain ⟨hr,hn⟩ := (b.positive _).mp hc
  exact first_of_negated hr hn

theorem First.extract [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B]
    (z : First d w a) (hs : d.PositiveHeights) (redL : L.Reductive)
    (b : RootPosition d ι dL e w) :
    ∃ R : Finset D.P, Cascade dL.coroot (dL.perp dL.roots (e.symm a)) R ∧
      dL.cascade = insert (e.symm a) R ∧ (e.symm a) ∉ R ∧
      levi_cascade dL e = insert a (R.map e.toEquiv.toEmbedding) ∧
      a ∉ R.map e.toEquiv.toEmbedding := by
  obtain ⟨rank,_⟩ := root_structure K L redL D dL
  have hh := z.highest hs b
  obtain ⟨R,hr,he⟩ := rank.support.subsystem.extract dL.recursion hh
  have hn : e.symm a ∉ R := by
    intro h
    have h₀ := (Finset.mem_filter.mp (hr.subset h)).2
    rw [(dL.reflection _ hh.1).1] at h₀
    exact (by decide : (2 : ℤ) ≠ 0) h₀
  refine ⟨R,hr,he,hn,?_,?_⟩
  · rw [levi_cascade,he,Finset.map_insert]
    exact congrArg (fun x => insert x (R.map e.toEquiv.toEmbedding)) (e.apply_symm_apply a)
  rintro h
  obtain ⟨c,hc,he'⟩ := Finset.mem_map.mp h
  exact hn ((e.eq_symm_apply.mpr he') ▸ hc)

end
end PhaseTwo.Slice
