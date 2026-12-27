import PhaseTwo.SliceRestriction
import PhaseTwo.RepRootSingle

/-!
# The residual cascade in the ambient Lie algebra

Each remaining root is on a singleton string. The ambient point is the
sum of the distinguished negative vector and these remaining vectors.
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

variable {E : Type} [CommRing E] [Algebra K E] {Q : AffineGroup K C}
    {R : AffineGroup K E} {V : Q.Flag} {W : R.Flag} {dQ : V.Data} {dR : W.Data}
    {j : V.P →ₗ[ℤ] F.P} {ιR : R.Hom Q} {ε : W.P ≃ₗ[ℤ] V.P} {u : V.P ≃ₗ[ℤ] V.P}

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    [Algebra.FiniteType K B] [Algebra.FiniteType K C] [Algebra.FiniteType K E]
    {p : d.RootGroups}

omit [Algebra.FiniteType K A] [CharP K 2] in
theorem First.singleton (z : First d w a) (g : d.DominantRoot a)
    (hb : b ∈ d.roots) (hn : w b = -b) (hp : Lattice.pair b (d.coroot a) = 0)
    {t : G.lie} (ht : F.T.Weight (-b) t) : t ∈ singlePart d a := by
  apply single_mem ((d.mem_signedRoots _).mpr (.inr (by rwa [neg_neg])))
    (by rw [neg_pair,hp,neg_zero]) _ ht
  intro h
  have hh : d.StringCenter a b := by simpa only [neg_neg] using h.negative g
  have hm := z.maximal (a+b) hh.top (by rw [map_add,z.neg,hn,neg_add])
  exact (lt_add_of_pos_right (d.height a) (g.support.positive _ hb)).not_ge
    (by rw [height,height,← add_pair];exact hm)

omit [Algebra.FiniteType K A] [Algebra.FiniteType K C] [Algebra.FiniteType K E] in
theorem tail_sum (z : First d w a) (g : d.DominantRoot a)
    (b : RootPosition d ι dL e w) (redL : L.Reductive)
    (pr : Projected d (reflEquiv d a z.root) dQ j)
    (hu : ∀ t, j (u t) = w (j t)) (r : RootPosition dQ ιR dR ε u)
    (hR : dR.RootSupport) (p : d.RootGroups) :
    cascadeSumVec p (levi_cascade dL e) =
      p.vectors a + ∑ c ∈ dR.cascade, p.vectors (j (ε c)) := by
  obtain ⟨Z,hZ,_,_,he,hn⟩ := z.extract g.support.positive redL b
  obtain ⟨i,hi,hr⟩ := perpendicular z b pr hu r
  obtain ⟨Z',hZ',he',_⟩ := hr.cascade hZ
  have hh := hR.component_cascade.unique ((hR.subsystem.cascade_iff hR.positive).mp hZ')
  rw [cascadeSumVec,he,Finset.sum_insert hn,Finset.sum_map,← he',← hh,
    Finset.sum_image (hr.inj.mono dR.recursion.subset)]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  exact congrArg p.vectors (hi c)

omit [Algebra.FiniteType K A] [Algebra.FiniteType K C] [Algebra.FiniteType K E] in
theorem tail_single (z : First d w a) (g : d.DominantRoot a)
    (pr : Projected d (reflEquiv d a z.root) dQ j)
    (hu : ∀ t, j (u t) = w (j t)) (r : RootPosition dQ ιR dR ε u)
    (p : d.RootGroups) :
    (∑ c ∈ dR.cascade, p.vectors (j (ε c))) ∈ singlePart d a := by
  apply Submodule.sum_mem
  intro c hc
  obtain ⟨hm,hneg⟩ := (r.positive c).mp (dR.recursion.subset hc)
  have hp := (reflection_fixed z.root _).mp (pr.fixed (ε c))
  have ht := (pr.positive _).mp hm
  exact z.singleton g ht (by rw [← hu,hneg,map_neg]) hp (p.vectors_weight ht)

theorem tail_null (g : d.DominantRoot a) (h : p.RootSpaces)
    {t : G.lie} (ht : t ∈ singlePart d a) (h₀ : G.rsq (p.vectors a + t) = 0) :
    G.rsq t = 0 := by
  obtain ⟨hm,he,_⟩ := single_fixed g h ht
  have hu := low_square g h 1 hm.1
  rwa [lowBlock,one_smul,he,h₀,eq_comm] at hu

end
end PhaseTwo.Slice
