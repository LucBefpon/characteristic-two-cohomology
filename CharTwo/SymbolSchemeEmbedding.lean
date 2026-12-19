import CharTwo.SymbolSchemeLaurent

/-!
# Closed embeddings of split tori in functor and ring language

Surjectivity of the Laurent pullback is equivalent to injectivity on
all test algebras together with a common ideal cutting out the image.
The coordinates required by the theorem follow from this surjection.
-/
namespace CharTwo.AffineGroup.SplitMap
noncomputable section
set_option autoImplicit false
variable {K A S : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing S] [Algebra K S] {G : AffineGroup K A} {r : ℕ} {f : G.SplitMap r}

theorem ClosedImmersion.surjective (h : f.ClosedImmersion) : Function.Surjective f.pull := by
  obtain ⟨hi,I,he⟩ := h
  let q : G.Point (A ⧸ I) := ⟨Ideal.Quotient.mkₐ K I⟩
  obtain ⟨x,hx⟩ := (he _ q).mpr (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  have hI : I ≤ RingHom.ker f.pull.toRingHom :=
    (he _ (f.hom _ (universal K r))).mp ⟨_,rfl⟩
  let p := Ideal.Quotient.liftₐ I f.pull hI
  have ht : (fun i => Units.map p.toRingHom.toMonoidHom (x i)) = universal K r := by
    apply hi (Laurent K r)
    rw [← f.natural,hx]
    rfl
  have hp : p.comp (eval K x) = AlgHom.id K (Laurent K r) := by
    have hu : tuple (p.comp (eval K x)) = tuple (AlgHom.id K (Laurent K r)) := by
      funext i
      apply Units.ext
      change p (eval K x (universal K r i)) = (universal K r i : Laurent K r)
      have hv : eval K x (universal K r i) = (x i : A ⧸ I) :=
        congrArg (fun t => (t i : A ⧸ I)) (tuple_eval x)
      rw [hv]
      exact congrArg (fun t => (t i : Laurent K r)) ht
    exact (eval_tuple _).symm.trans ((congrArg (eval K) hu).trans (eval_tuple _))
  intro b
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (eval K x b)
  refine ⟨a,?_⟩
  change p (Ideal.Quotient.mk I a) = b
  rw [ha]
  exact DFunLike.congr_fun hp b

theorem closed_of_surjective (h : Function.Surjective f.pull) : f.ClosedImmersion := by
  constructor
  · intro S _ _ t u he
    have hp : eval K t = eval K u := by
      apply AlgHom.ext
      intro z
      obtain ⟨a,rfl⟩ := h z
      rw [← f.hom_eval,← f.hom_eval,he]
    exact (tuple_eval t).symm.trans ((congrArg tuple hp).trans (tuple_eval u))
  refine ⟨RingHom.ker f.pull.toRingHom,fun S _ _ y => ⟨?_,?_⟩⟩
  · rintro ⟨t,rfl⟩ a ha
    change (f.hom S t).eval a = 0
    rw [f.hom_eval,show f.pull a = 0 from ha,map_zero]
  intro hy
  let p := f.pull.liftOfSurjective h y.eval hy
  refine ⟨tuple p,Point.ext (AlgHom.ext fun a => ?_)⟩
  rw [f.hom_eval,eval_tuple]
  exact AlgHom.liftOfSurjective_apply _ h _ hy a

theorem closed_iff_surjective (f : G.SplitMap r) :
    f.ClosedImmersion ↔ Function.Surjective f.pull :=
  ⟨ClosedImmersion.surjective,closed_of_surjective⟩

namespace ClosedImmersion
variable (h : f.ClosedImmersion)

def equations : G.SubgroupEquations where
  ideal := h.2.choose
  points S _ _ := (f.hom S).range
  test := h.2.choose_spec

include h in
theorem closed : G.Closed ((f.hom K).range : Set (G.Point K)) := by
  have hc := h.equations.immersion.image_closed
  rw [h.equations.range] at hc
  exact hc

include h in
theorem coordinate (i : Fin r) : ∃ a : A, ∀ (S : Type) [CommRing S] [Algebra K S]
    (t : Fin r → Sˣ), (f.hom S t).eval a = (t i : S) := by
  obtain ⟨a,ha⟩ := h.surjective (universal K r i)
  refine ⟨a,fun S _ _ t => ?_⟩
  rw [f.hom_eval,ha]
  exact congrArg (fun u => (u i : S)) (tuple_eval (K := K) t)

def torus : G.Torus r where
  τ := f.hom K
  closed := h.closed
  regular := f.regular
  coordinates i := ⟨(h.coordinate i).choose,(h.coordinate i).choose_spec K⟩

theorem torus_ground : h.torus.τ = f.hom K := rfl

end ClosedImmersion
end
end CharTwo.AffineGroup.SplitMap
