import QuotAtlasUniqueness
import QuotAtlasFunctions

/-! Equivariant global coordinates on any other presentation of the
same quotient. The constructed open supplies the comparison maps. -/
namespace QuotAtlas
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] {G : AffineGroup K A} {P Q : Target K} {J : G.SubgroupEquations}
    {X : G.AlgebraAction R} {j : R →ₐ[K] A} {hc : Covers j (charts j)}

def valueAt (Q : Target K) (q : Q.obj S) : global Q →ₐ[K] S where
  toFun a := atPoint (P := Q) a.val q
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def functionsIso {f : Morphism P Q} {g : Morphism Q P}
    (hi : f.comp g = idTest Q) (hj : g.comp f = idTest P) : global P ≃ₐ[K] global Q :=
  AlgEquiv.ofAlgHom (onFunctions g) (onFunctions f)
    (by change onFunctions (f.comp g) = _; rw [hi]; rfl)
    (by change onFunctions (g.comp f) = _; rw [hj]; rfl)

def Recover (J : G.SubgroupEquations) (X : G.AlgebraAction R) (j : R →ₐ[K] A) : Prop :=
  ∃ hc : Covers j (charts j),
    CosetModel J (parameter G hc) ∧
    ∀ (Q : Target K) (σ : Morphism (groupFunctor G) Q), Invariant J σ →
      (∀ (P : Target K) (a : Morphism (groupFunctor G) P),
        Invariant J a → ∃! m : Morphism Q P, m.comp σ = a) →
      ∃ m : Homogeneous J σ,
        ∃! g : Morphism Q (represented K (charts j)),
          g.comp σ = parameter G hc ∧
          (∃ f : Morphism (represented K (charts j)) Q, f.comp (parameter G hc) = σ ∧
            f.comp g = idTest Q ∧ g.comp f = idTest (represented K (charts j))) ∧
          ∃! e : R ≃ₐ[K] global Q,
            (pullGlobal σ).comp e.toAlgHom = j ∧
            e.toAlgHom = (onFunctions g).comp (restrictGlobal K (charts j)) ∧
            (∀ {S : Type} [CommRing S] [Algebra K S] (q : Q.obj S) (a : G.Point S),
              (valueAt Q (m.act a q)).comp e.toAlgHom =
                X.point ((valueAt Q q).comp e.toAlgHom) a⁻¹) ∧
            ∀ {S : Type} [CommRing S] [Algebra K S] (q : Q.obj S) (a : G.Point K) (r : R),
              valueAt Q (m.act (base S a)⁻¹ q) (e r) = valueAt Q q (e (X.act a r))

theorem recover (h : Homogeneous J (parameter G hc)) (hj : X.Equivariant G.leftRegular j)
    (hb : Function.Bijective (restrictGlobal K (charts j))) : Recover J X j := by
  refine ⟨hc,coset_model h,?_⟩
  intro Q σ inv hall
  obtain ⟨m,g,⟨hg,f,hf,hi,hi'⟩,hu⟩ := compare_alternate h σ inv hall
  let e := (AlgEquiv.ofBijective _ hb).trans (functionsIso hi hi')
  have pull : (pullGlobal σ).comp e.toAlgHom = j := congrArg
    (fun b : Morphism (groupFunctor G) (represented K (charts j)) => (b.app G.generic).val) hg
  refine ⟨m,g,⟨hg,⟨f,hf,hi,hi'⟩,e,⟨pull,rfl,?_,?_⟩,?_⟩,fun g' he => hu g' ⟨he.1,he.2.1⟩⟩
  · intro S _ _ q a
    change (g.app (m.act a q)).val = X.point (g.app q).val a⁻¹
    rw [h.act_compared m hg,action_formula hj]
  · intro S _ _ q a r
    change (g.app (m.act (base S a)⁻¹ q)).val r = (g.app q).val (X.act a r)
    rw [h.act_compared m hg,point_formula hj]
    rfl
  intro e' he'
  exact AlgEquiv.ext fun r => global_injective m.cover (DFunLike.congr_fun
    (he'.1.trans pull.symm) r)

#print axioms functionsIso
#print axioms recover

end
end QuotAtlas
