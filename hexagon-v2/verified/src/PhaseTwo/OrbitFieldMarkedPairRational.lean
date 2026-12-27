import PhaseTwo.OrbitFieldMarkedPairLevi

/-! One point, its actual partner and their canonical line in a prescribed geometric orbit. -/
namespace PhaseTwo.OrbitFieldMarkedPair
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.Rigidity CharTwo.Extension.RootWeights CharTwo.Extension.FixedVector
open CharTwo.Extension.FixedVectorOrbit CharTwo.Extension.Integration
open HeightConjugate KernelField LineField OrbitField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 960000
open CharTwo.AstraSprint
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} [Field L] [Algebra K L]
    [CharP L 2] [IsAlgClosed L] (red : G.Reductive) {F : (G.extendField L).Flag}
    {σ : (splitTorus K F.rank).Hom G}
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)
variable {B : Type} [CommRing B] [Algebra L B] [Algebra.FiniteType L B]
    {H : AffineGroup L B} {P : H.Flag} {d : F.Data} {b : P.Data}
    {e : P.P ≃ₗ[ℤ] F.P} {ι : H.Hom (G.extendField L)}

/-- The two marked points are paired already over the ground field and are
carried by a single geometric conjugation to the given pair. -/
def HasPair (red : G.Reductive) (x : Null (G.extendField L)) : Prop :=
  ∃ (p : Null G) (q : Invol G), Pair red p q ∧ (∃! φ, Canonical red p φ) ∧
    ∃ g : (G.extendField L).Point L, x = tr (extendNull red L p) g ∧
      (expPoint (red.extendField L) x).val = g * extendPoint L q.val * g⁻¹

omit [IsAlgClosed L] [CharP L 2] in
theorem at_one {p : Null G} (h : ∃! φ, Canonical red p φ) : ∃ q : Invol G, Pair red p q := by
  obtain ⟨y,hy,_⟩ := (all_points_iff red p).mpr h 1
  rw [show scale p 1 = p from Subtype.ext (one_smul K _)] at hy
  refine ⟨G.involutionPoints y,?_⟩
  change SquarePair.Paired red _ (G.involutionPoints.symm (G.involutionPoints y))
  rwa [Equiv.symm_apply_apply]

theorem of_line {p : Null G} {x : Null (G.extendField L)}
    (h : ∃! φ, Canonical red p φ) (g : (G.extendField L).Point L)
    (hg : x = tr (extendNull red L p) g) : HasPair red x := by
  obtain ⟨q,hq⟩ := at_one red h
  refine ⟨p,q,hq,h,g,hg,?_⟩
  have he := (pair_closed _ _ _).mp ((pair_extend L red p q).mpr hq)
  exact (congrArg (fun u => (expPoint (red.extendField L) u).val) hg).trans
    ((expPoint_equivariant _ g _).trans (by rw [he]; rfl))

include hs in
theorem has_pair (d : F.Data) (x : Null (G.extendField L)) : HasPair red x := by
  obtain ⟨B,hB,aB,fB,H,redH,ι,hι,P,b,r,e,w,⟨g,hg⟩,_,h,_⟩ :=
    Rep.lie_representative_at (red.extendField L) d x
  obtain ⟨p,k,hk,hφ⟩ := levi_line red hs h.matches hι redH r
  apply of_line red hφ (g*k)
  exact Subtype.ext (hg.trans (by rw [hk]; exact (localAd_mul _ _ _).symm))

theorem marked_reps (h : SplitField.Marked G L) (x : Null (G.extendField L)) :
    HasPair red x := by
  obtain ⟨F,σ,hs⟩ := h
  obtain ⟨d⟩ := F.data_exists (red.extendField L)
  exact has_pair red hs d x

end
end PhaseTwo.OrbitFieldMarkedPair
