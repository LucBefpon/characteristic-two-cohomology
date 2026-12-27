import PhaseTwo.ManuscriptEmbeddingField

/-!
# The canonical identities on the function field
-/
namespace PhaseTwo.ManuscriptEmbedding
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.Cartier
open CharTwo.Vertex.FRegular _root_.PhaseTwo.Trace
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 170000

variable {K A R S E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [Field E] [Algebra K E]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {Y : G.AlgebraAction S} {j : R →ₐ[K] A} {C : R →+ R}

variable [IsDomain R] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]
    {D : E →+ E}

theorem translate_inverse (g : G.Point K) (x : E) :
    translate X E g (translate X E g⁻¹ x) = x := by
  obtain ⟨a,b,hb,hx⟩ := Jacobson.clear_square R x
  apply mul_right_cancel₀ (Jacobson.denominator_ne_zero E hb)
  have h := congrArg (translate X E g) (congrArg (translate X E g⁻¹) hx)
  rw [map_mul,translate_base,translate_base,map_mul,translate_base,translate_base,
    Canonical.act_inv_apply,Canonical.act_inv_apply] at h
  exact h.trans hx.symm

theorem conjugate (g : G.Point K) {U : R →+ R} {V : E →+ E}
    (hd : Extension C D) (hv : Extension U V) (t : K)
    (hu : ∀ x, X.act g (C (X.act g⁻¹ x)) = C x + U (t • x))
    (x : E) : translate X E g (D (translate X E g⁻¹ x)) = D x + V (t • x) := by
  obtain ⟨a,b,hb,hx⟩ := Jacobson.clear_square R x
  have he : t • x * algebraMap R E (b^2) = algebraMap R E (t • a) := by
    rw [smul_mul_assoc,hx]
    exact (map_smul (IsScalarTower.toAlgHom K R E) t a).symm
  have hg := congrArg (translate X E g⁻¹) hx
  rw [map_mul,translate_base,translate_base,map_pow] at hg
  have he' := congrArg (translate X E g) (hd.clear hg)
  rw [map_mul,translate_base,translate_base,Canonical.act_inv_apply,hu,map_add] at he'
  apply mul_left_cancel₀ (show algebraMap R E b ≠ 0 from mt IsFractionRing.to_map_eq_zero_iff.mp hb)
  rw [he',mul_add,hd.clear hx,hv.clear he]

/-- Conjugation here acts on the common rational function field, so the
identities restrict to all open sets where the translates are defined. -/
structure RationalCanonical (d : F.Data) (X : G.AlgebraAction R) (D : E →+ E) : Prop where
  linear : FLinear 1 D
  one : D 1 = 1
  torus : ∀ (t : TorusPoints K F.rank) (x : E),
    translate X E (F.T.τ t) (D x) = D (translate X E (F.T.τ t) x)
  root : ∀ a ∈ simpleRoots d.roots, ∀ r : d.Root a,
    ∃ V : E →+ E, FLinear 1 V ∧ ∀ (t : K) (x : E),
      translate X E (r.plus.u t) (D (translate X E (r.plus.u t)⁻¹ x)) = D x + V (t • x)

theorem rational (h : BCanonical d X C) (hd : Extension C D) : RationalCanonical d X D := by
  refine ⟨hd.linear,?_,fun t => hd.commutes _ (h.torus t),?_⟩
  · simpa only [map_one,h.one] using hd.base 1
  intro a ha r
  obtain ⟨U,hu,hr⟩ := h.root a ha r
  obtain ⟨V,hv⟩ := extend (E := E) hu
  exact ⟨V,hv.linear,fun t => conjugate _ hd hv t (hr t)⟩

end
end PhaseTwo.ManuscriptEmbedding
