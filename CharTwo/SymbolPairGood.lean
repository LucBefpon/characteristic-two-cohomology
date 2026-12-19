import CharTwo.SymbolPairTransport

/-!
# Transport of stages and quotient maps of a good filtration

No distinctness of the successive stages is required. Each strict step
uses pullback on regular sections and the corresponding integral label.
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

theorem Intertwines.inverse_act (h : i.Intertwines X.rep Y.rep u.toLinearEquiv)
    (x : S) (g : G.Point K) : u.symm (X.act g x) = Y.act (i.hom.point g) (u.symm x) := by
  apply u.injective
  rw [u.apply_symm_apply,← h.act,u.apply_symm_apply]

def stageEquiv (u : R ≃ₐ[K] S) (V : Submodule K R) :
    V.comap u.symm.toLinearMap ≃ₗ[K] V where
  toFun x := ⟨u.symm x.val,x.property⟩
  invFun y := ⟨u y.val,show u.symm (u y.val) ∈ V from by rw [u.symm_apply_apply];exact y.property⟩
  left_inv x := Subtype.ext (u.apply_symm_apply x.val)
  right_inv y := Subtype.ext (u.symm_apply_apply y.val)
  map_add' x y := Subtype.ext (map_add u.symm x.val y.val)
  map_smul' a x := Subtype.ext (map_smul u.symm.toLinearMap a x.val)

namespace Alignment

variable {F : G.Flag} {J : H.Flag} (c : i.Alignment F J)
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (b : F.Data) (d : J.Data) (s : G.Reductive) (t : H.Reductive)
    (h : i.Intertwines X.rep Y.rep u.toLinearEquiv)

def good (r : d.GoodFiltration Y) : b.GoodFiltration X where
  stage n := (r.stage n).comap u.symm.toLinearMap
  zero := by
    rw [r.zero]
    ext x
    change u.symm x ∈ (⊥ : Submodule K R) ↔ _
    rw [Submodule.mem_bot,Submodule.mem_bot,← map_zero u.symm,u.symm.injective.eq_iff]
  mono _ _ he := Submodule.comap_mono (r.mono he)
  exhaustive x := r.exhaustive (u.symm x)
  stable n g x hx := by
    change u.symm (X.act g x) ∈ r.stage n
    rw [h.inverse_act]
    exact r.stable n _ _ hx
  factor n := by
    rcases r.factor n with e | ⟨a,ha,p,hp,hz,he⟩
    · exact Or.inl (congrArg (Submodule.comap u.symm.toLinearMap) e)
    let v := stageEquiv u (r.stage (n+1))
    let q := c.sections b d s t a
    refine Or.inr ⟨c.e a,(c.dominant b d a).mpr ha,q.toLinearMap.comp (p.comp v.toLinearMap),
      q.surjective.comp (hp.comp v.surjective),fun x => ?_,fun g x => ?_⟩
    · change q (p (v x)) = 0 ↔ _
      rw [← map_zero q,q.injective.eq_iff,hz]
      rfl
    · have ht := c.translates b d s t a g (p (v x))
      simp only [Flag.Data.costandard,Induced.onPoints] at ht
      refine Eq.trans ?_ ht.symm
      rw [← he]
      apply congrArg q
      apply congrArg p
      exact Subtype.ext (h.inverse_act x.val g)

theorem good_stage (r : d.GoodFiltration Y) (n : ℕ) (x : R) :
    u x ∈ (c.good b d s t h r).stage n ↔ x ∈ r.stage n := by
  change u.symm (u x) ∈ r.stage n ↔ _
  rw [u.symm_apply_apply]

include c h s t in
theorem weight_conclusion (w : d.WeightConclusion Y) : b.WeightConclusion X := by
  obtain ⟨⟨p⟩,⟨q⟩,⟨r⟩⟩ := w
  exact ⟨⟨c.upperIso b d t h p⟩,⟨c.heightIso b d s t h q⟩,⟨c.good b d s t h r⟩⟩

end Alignment
end
end CharTwo.AffineGroup.Isomorphism
