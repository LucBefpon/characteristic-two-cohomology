import CharTwo.RationalHeight

/-! # Transport of upper invariants and good filtration quotients -/
namespace CharTwo
noncomputable section
set_option autoImplicit false

variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] {G : AffineGroup K A} {X : G.AlgebraAction R}
    {Y : G.AlgebraAction S} {e : R ≃ₐ[K] S}

namespace AffineGroup.RationalIso
variable [Infinite K] {F : G.Flag} (h : RationalIso X Y e) (d : F.Data)

def upperMap (F : G.Flag) : X.upperFixed F →ₐ[K] Y.upperFixed F :=
  (e.toAlgHom.comp (X.upperFixed F).val).codRestrict (Y.upperFixed F) (fun x g hg =>
    (h.act g x.val).trans (congrArg e (x.property g hg)))

def upperEquiv (F : G.Flag) : X.upperFixed F ≃ₐ[K] Y.upperFixed F :=
  AlgEquiv.ofAlgHom (h.upperMap F) (h.symm.upperMap F)
    (AlgHom.ext fun x => Subtype.ext (e.apply_symm_apply x.val))
    (AlgHom.ext fun x => Subtype.ext (e.symm_apply_apply x.val))

def upperIso (t : d.UpperIso Y) : d.UpperIso X where
  equiv := (h.upperEquiv F).trans t.equiv
  weight a x := (h.weight d a x.val).symm.trans (t.weight a (h.upperEquiv F x))

variable (J : d.GoodFiltration Y)

def stageEquiv (e : R ≃ₐ[K] S) (V : Submodule K S) :
    V.comap e.toLinearMap ≃ₗ[K] V :=
  e.toLinearEquiv.ofSubmodules _ _ (Submodule.map_comap_eq_of_surjective e.surjective V)

include h in
theorem stable (n : ℕ) (g : G.Point K) (x : R) (hx : x ∈ (J.stage n).comap e.toLinearMap) :
    X.act g x ∈ (J.stage n).comap e.toLinearMap := by
  change e (X.act g x) ∈ J.stage n
  rw [← h.act]
  exact J.stable n g _ hx

/-- Pull back every stage and every quotient comparison. -/
def good : d.GoodFiltration X where
  stage n := (J.stage n).comap e.toLinearMap
  zero := by rw [J.zero,Submodule.comap_bot,LinearMap.ker_eq_bot]; exact e.injective
  mono _ _ hm := Submodule.comap_mono (J.mono hm)
  exhaustive x := J.exhaustive (e x)
  stable := h.stable d J
  factor n := by
    rcases J.factor n with hn | ⟨a,ha,p,hp,hk,he⟩
    · exact Or.inl (congrArg (fun V : Submodule K S => V.comap e.toLinearMap) hn)
    let t := stageEquiv e (J.stage (n+1))
    refine Or.inr ⟨a,ha,p.comp t.toLinearMap,hp.comp t.surjective,fun x => hk (t x),?_⟩
    intro g x
    refine Eq.trans (congrArg p ?_) (he g (t x))
    exact Subtype.ext (h.act g x.val).symm

include h in
theorem conclusion (u : d.WeightConclusion Y) : d.WeightConclusion X :=
  ⟨u.upper.map (h.upperIso d),u.height.map (h.heightIso d),u.good.map (h.good d)⟩

end AffineGroup.RationalIso
end
end CharTwo
