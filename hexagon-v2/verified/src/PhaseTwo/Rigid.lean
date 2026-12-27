import PhaseTwo.RigidPath

/-!
# Infinitesimal rigidity of the graded cohomology algebra

An equivariant derivation of strictly positive homogeneous degree is zero.
The argument is on the reduced stabilizer cover and applies to every connected
reductive group over an algebraically closed field of characteristic two.
-/

namespace PhaseTwo
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Extension.Splitting
open PhaseTwo.Rigid
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A}

theorem positive_equivariant_derivation_zero (red : G.Reductive) (m : ℕ) (hm : 0 < m)
    (D : G.FirstExt →ₗ[K] G.FirstExt)
    (hD : ∀ x y, D (x*y) = D x * y + x * D y)
    (he : ∀ (u : G.Dual) x, G.extAction.rep.action u (D x) = D (G.extAction.rep.action u x))
    (hdegree : ∀ q x, x ∈ G.FirstExtq q → D x ∈ G.FirstExtq (q + m)) :
    ∀ x, D x = 0 := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨r⟩ := d.cascadeParameters_exist red
  obtain ⟨_,hx,_,o⟩ := r.manuscript red
  obtain ⟨v,hv⟩ := exists_lift o D hD he
  obtain ⟨w,hw,hs⟩ := supported_lift o hv hdegree
  have hb := bracket_zero o hw hm hs
  obtain ⟨c,hc,hfix⟩ := Integrates.stabilizer_path red r (hs.integrates red hm) hb
  let X := G.coneAction red.smooth
  let y := coneEval r.X hx
  have hmem (t : K) : Point.specializeAt t c ∈ X.stabilizer y :=
    (mem_cone_stabilizer_iff red.smooth hx _).mpr (hfix t)
  have ha (x : G.FirstExt) : atX red hx x ∈ G.rightInvariants (X.stabilizer y) :=
    X.orbitRoot_invariant y red.extEvaluation.toAlgHom red.smooth (Untwist.of K G.FirstExt x)
  intro x
  apply root_injective red.smooth o.lie
  change atX red hx (D x) = atX red hx 0
  rw [← hw x,map_zero]
  apply G.separating_of_smooth red.smooth
  intro g
  rw [map_zero,← G.regular_apply,Cartier.value (G.separating_of_smooth red.smooth),
    ← atX_left]
  exact path_kills hc hmem (ha _)

end
end PhaseTwo

