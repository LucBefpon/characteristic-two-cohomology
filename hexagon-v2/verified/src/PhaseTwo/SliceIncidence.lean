import PhaseTwo.SliceRepresentatives

/-!
# Orbit incidence at the first reflection

The chosen reflection is itself a point of the smaller closure, by
the moving Levi support theorem. Incidence is checked on the paired
rational points, with no smoothness assumption on an orbit map.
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

variable [CharP K 2] {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    {hs : Function.Surjective π}
    {P : LieProjection (subtorus F.T hs) Q}

variable [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    [Algebra.FiniteType K C] [Algebra.FiniteType K E] {p : d.RootGroups}
variable {red : G.Reductive} {redQ : Q.Reductive} {x x₀ : Null G} {z z₀ : Null Q}

theorem on_group_ideal (red : G.Reductive) (x x₀ : Null G) :
    On red x (expPoint red x₀).val ↔ groupIdeal red x ≤ groupIdeal red x₀ := by
  constructor
  · intro h f hf
    obtain ⟨a,rfl⟩ := Inversion.restrict_surjective G.σ f
    apply (Ideal.Quotient.eq_zero_iff_mem (I := groupIdeal red x₀)).mp
    change groupRestrict red x₀ a = 0
    rw [group_zero]
    exact fun g => on_iff.mp (h.conj g) a (Ideal.Quotient.eq_zero_iff_mem.mpr hf)
  intro h
  apply on_iff.mpr
  intro a ha
  have hu : groupRestrict red x₀ a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (h (Ideal.Quotient.eq_zero_iff_mem.mp ha))
  simpa only [one_mul,inv_one,mul_one] using (group_zero red x₀ a).mp hu 1

theorem on_lie_ideal (red : G.Reductive) (x x₀ : Null G) :
    x₀.val ∈ Span.closure x ↔ coneIdeal x ≤ coneIdeal x₀ := by
  constructor
  · intro h f hf
    obtain ⟨a,rfl⟩ := G.polyD.restrict_surjective f
    apply (quotient_zero x₀.property _).mp
    change lieRestrict x₀ a = 0
    rw [lie_zero red]
    obtain ⟨l,hl⟩ := (mem_closure _ _).mp h
    intro g
    have he : (tr x₀ g).val ∈ Span.closure x :=
      (mem_closure _ _).mpr ⟨_,lie_mark red g hl⟩
    exact he a ((quotient_zero x.property _).mpr hf)
  intro h a ha
  have hu : lieRestrict x₀ a = 0 :=
    (quotient_zero _ _).mpr (h ((quotient_zero _ _).mp ha))
  simpa only [localAd_one] using (lie_zero red x₀ a).mp hu 1

theorem paired_incidence (red : G.Reductive) (x x₀ : Null G) :
    On red x (expPoint red x₀).val ↔ x₀.val ∈ Span.closure x := by
  rw [on_group_ideal,on_lie_ideal red,inclusion_iff red]

theorem on_trans (h : On red x (expPoint red x₀).val) (h' : On red x₀ n) :
    On red x n := by
  apply on_iff.mpr
  intro a ha
  exact on_iff.mp h' a (Ideal.Quotient.eq_zero_iff_mem.mpr
    ((on_group_ideal red x x₀).mp h (Ideal.Quotient.eq_zero_iff_mem.mp ha)))

theorem on_moving (red : G.Reductive) (d : F.Data)
    (hc : IsConj (expPoint red x).val n) (hn : F.Implements n w.toLinearMap)
    {r : ℕ} {τ : F.P →ₗ[ℤ] CharTwo.Lattice r} {hτ : Function.Surjective τ}
    (b : Plus F w n hτ) (hy : y ∈ transverse (subtorus F.T hτ))
    (hi : y^2 = 1) : On red x y := by
  let J := transverse (subtorus F.T hτ)
  let ι := Hull.incl J
  let redL := central_reductive red d hτ
  have hι : ι.point (Hull.member J hy) = y := Hull.incl_member J hy
  have hi' : (Hull.member J hy)^2 = 1 :=
    (Hull.point_inj J) (by rw [map_pow,map_one,Hull.incl_member,hi])
  obtain ⟨t,ht⟩ := (expEquiv redL).surjective ⟨_,hi'⟩
  have ht' : (expPoint redL t).val = Hull.member J hy := congrArg Subtype.val ht
  have hu : (expPoint red (lieImage ι t)).val = y := by
    rw [show (expPoint red (lieImage ι t)).val = ι.point (expPoint redL t).val from
      expPoint_levi redL red ι (central_isLevi _) t,ht',hι]
  rw [← hu,paired_incidence]
  exact supported_closure red d hc hn b _ ((Hull.tangent J).le ⟨t.val,rfl⟩)
    (lieImage ι t).property

theorem first_on (red : G.Reductive) (d : F.Data)
    (hc : IsConj (expPoint red x).val n) (hn : F.Implements n w.toLinearMap)
    (l : First d w a) (r : d.Root a) : On red x r.n := by
  have hi := (invol_iff n).mpr (conjugate_inv ((invol_iff _).mp (expPoint red x).property) hc)
  obtain ⟨s,π,hs,b⟩ := plus_exists hn hi
  exact on_moving red d hc hn b (reflection_subcentral hs ((b.kernel _).mpr l.neg) r)
    ((invol_iff _).mpr r.inv)

end
end PhaseTwo.Slice
