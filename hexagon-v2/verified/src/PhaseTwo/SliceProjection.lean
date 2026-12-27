import PhaseTwo.SliceTail

/-!
# The differential of the quotient on root lines

The kernel on the centralizer is toral, hence contains no nonzero
square-zero vector. The proof works for the actual coordinate projection
to the central quotient of the transverse Levi.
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

def Aligned (F : G.Flag) {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    (hs : Function.Surjective π) (V : Q.Flag) (j : V.P →ₗ[ℤ] F.P)
    (P : LieProjection (subtorus F.T hs) Q) : Prop :=
  ∀ (x : G.lie), x ∈ subgroupLie (transverse (subtorus F.T hs)) →
    ∀ b : V.P, F.T.Weight (j b) x → V.T.Weight b (P.map x)

omit [CharP K 2] in
theorem character_action (x : G.lie) (b : V.P) (hw : F.T.Weight (j b) x)
    (t : TorusPoints K F.rank) :
    localAd (F.T.τ t) x = (character b (pullPoints K j t) : K) • x := by
  rw [hw,character_pull]

theorem aligned {q : (Hull.scheme (transverse (subtorus F.T hs))).Hom Q}
    {U : (Hull.scheme (transverse (subtorus F.T hs))).Torus F.rank}
    (hU : ∀ t, (Hull.incl (transverse (subtorus F.T hs))).point (U.τ t) = F.T.τ t)
    (hj : ∀ t, q.point (U.τ t) = V.T.τ (pullPoints K j t))
    (ht : V.T.τ.range = U.τ.range.map q.point)
    (hP : ∀ x, P.map ((Hull.incl (transverse (subtorus F.T hs))).tangent x) = q.tangent x) :
    Aligned F hs V j P := by
  intro x hx b hw v
  let H := transverse (subtorus F.T hs)
  obtain ⟨u,rfl⟩ := (Hull.tangent H).ge hx
  obtain ⟨_,⟨t,rfl⟩,he⟩ := ht.le (show V.T.τ v ∈ V.T.τ.range from ⟨v,rfl⟩)
  have hv := V.T.injective ((hj t).symm.trans he)
  subst v
  have hu := character_action _ b hw t
  rw [← hU,← Hom.adjoint_map] at hu
  rw [hP,← hj,← Hom.adjoint_map,← hP,hu,map_smul,hP]

variable [IsAlgClosed K] [Algebra.FiniteType K A] {p : d.RootGroups}

theorem Aligned.vector (H : Aligned F hs V j P) (red : G.Reductive)
    (g : d.DominantRoot a) (pr : Projected d (reflEquiv d a g.root) dQ j)
    (h : Anti F (reflEquiv d a g.root) n hs) (p : d.RootGroups)
    {c : V.P} (hc : c ∈ dQ.roots) :
    P.map (p.vectors (j c)) ≠ 0 ∧ V.T.Weight (-c) (P.map (p.vectors (j c))) := by
  have hr := (pr.positive _).mp hc
  have hw := p.vectors_weight hr
  have hm : p.vectors (j c) ∈ subgroupLie (transverse (subtorus F.T hs)) := by
    apply central_of_ad red
    intro t
    rw [subtorus_at,hw,character_pull,map_neg,(h.kernel _).mpr (pr.fixed c),neg_zero,
      character_zero,Units.val_one,one_smul]
  refine ⟨fun he => ?_,H _ hm _ (by rw [map_neg]; exact hw)⟩
  exact p.vectors_ne g.support g.reduced hr
    ((subtorus F.T hs).tangent_sq_zero ((P.ker _ hm).mp he) (p.vectors_square hr))

end
end PhaseTwo.Slice
