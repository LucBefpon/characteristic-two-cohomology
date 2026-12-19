import CharTwo.SymbolPairCartan
import CharTwo.IncreasingMap

/-!
# The two algebra constructions on the left in Theorem B

Conjugation of the pair transports the upper unipotent invariants.
The comparison for the associated graded algebra is the quotient
of the coefficientwise transport on the actual Rees algebra.
-/
namespace CharTwo.AffineGroup.Isomorphism
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {H : AffineGroup K B} (i : G.Isomorphism H)

variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {X : G.AlgebraAction S} {Y : H.AlgebraAction R} {u : R ≃ₐ[K] S}

variable {i}

theorem Intertwines.act (h : i.Intertwines X.rep Y.rep u.toLinearEquiv)
    (x : R) (g : G.Point K) : X.act g (u x) = u (Y.act (i.hom.point g) x) := by
  rw [← X.act_rep,← Y.act_rep]
  exact h g x

theorem unipotent_iff (i : G.Isomorphism H) {M : Subgroup (G.Point K)}
    {N : Subgroup (H.Point K)} (h : ∀ g, i.hom.point g ∈ N ↔ g ∈ M) (x : G.Point K) :
    i.hom.point x ∈ unipotents N ↔ x ∈ unipotents M := by
  apply and_congr (h x)
  apply exists_congr
  intro n
  rw [← map_pow,← map_one (i.hom.point (R := K))]
  exact (i.points K).injective.eq_iff

namespace Alignment

variable {F : G.Flag} {J : H.Flag} (c : i.Alignment F J)
    (h : i.Intertwines X.rep Y.rep u.toLinearEquiv)

include c in
theorem upper_iff (g : G.Point K) : i.hom.point g ∈ J.U ↔ g ∈ F.U :=
  i.unipotent_iff c.positive g

include c in
theorem lower_iff (g : G.Point K) : i.hom.point g ∈ J.Uminus ↔ g ∈ F.Uminus :=
  i.unipotent_iff c.negative g

include c h in
theorem upper_fixed (x : R) : u x ∈ X.upperFixed F ↔ x ∈ Y.upperFixed J := by
  rw [AlgebraAction.mem_upperFixed,AlgebraAction.mem_upperFixed]
  constructor
  · intro hx g hg
    rw [← i.hom_point g]
    have hu := (c.upper_iff (i.inv.point g)).mp (by rw [i.hom_point];exact hg)
    exact u.injective ((h.act x _).symm.trans (hx _ hu))
  intro hx g hg
  rw [h.act,hx _ ((c.upper_iff _).mpr hg)]

def upperEquiv : Y.upperFixed J ≃ₐ[K] X.upperFixed F :=
  restrictAlg u _ _ (c.upper_fixed h)

theorem upperEquiv_val (x : Y.upperFixed J) : (c.upperEquiv h x).val = u x.val := rfl

variable [Infinite K] (b : F.Data) (d : J.Data)

include c h in
theorem filtered : (d.heightFiltration Y).Preserves (b.heightFiltration X) u.toAlgHom :=
  fun m x => (c.W b d h m x).mpr

include c h in
theorem filtered_inv : (b.heightFiltration X).Preserves (d.heightFiltration Y) u.symm.toAlgHom :=
  fun m x hx => (c.W b d h m (u.symm x)).mp (by
    change u (u.symm x) ∈ _
    rw [u.apply_symm_apply]
    exact hx)

def graded : d.GrW Y ≃ₐ[K] b.GrW X :=
  Increasing.grEquiv (c.filtered h b d) (c.filtered_inv h b d)

theorem graded_height (m : ℤ) (z : d.GrW Y) :
    c.graded h b d z ∈ (b.heightFiltration X).grade m ↔ z ∈ (d.heightFiltration Y).grade m :=
  Increasing.grEquiv_grade _ _ m z

theorem graded_leading (m : ℤ) (x : R) (hx : x ∈ d.W Y.rep m) :
    c.graded h b d (d.leading Y m x hx) =
      b.leading X m (u x) ((c.W b d h m x).mpr hx) :=
  (c.filtered h b d).grMap_term m ⟨x,hx⟩

theorem graded_component (m : ℤ) (z : d.GrW Y) :
    c.graded h b d ((d.heightFiltration Y).component m z) =
      (b.heightFiltration X).component m (c.graded h b d z) :=
  (c.filtered h b d).grMap_component m z

theorem graded_induced {U : Submodule K R} {V : Submodule K S}
    (he : ∀ x, u x ∈ V ↔ x ∈ U) (z : d.GrW Y) :
    b.inducedPiece X V (c.graded h b d z) ↔ d.inducedPiece Y U z := by
  constructor
  · intro hz m
    obtain ⟨y,hy,hm,hs⟩ := hz m
    obtain ⟨x,rfl⟩ := u.surjective y
    refine ⟨x,(c.W b d h m x).mp hy,(he x).mp hm,(c.graded h b d).injective ?_⟩
    rw [c.graded_component,c.graded_leading]
    exact hs
  intro hz m
  obtain ⟨x,hx,hm,hs⟩ := hz m
  refine ⟨u x,(c.W b d h m x).mpr hx,(he x).mpr hm,?_⟩
  have heq := congrArg (c.graded h b d) hs
  rw [c.graded_leading,c.graded_component] at heq
  exact heq

end Alignment
end
end CharTwo.AffineGroup.Isomorphism
