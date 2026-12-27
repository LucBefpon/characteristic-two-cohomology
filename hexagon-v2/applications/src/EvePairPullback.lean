import EvePairDescent

/-!
# Stability of descent under affine base change

For any chosen Cartesian model of a pullback, the next change of base
is a pullback of the original cover along the composite test. This avoids
any finiteness or reducedness restriction on the change of base.
-/
namespace EvePair
open PrimeSpectrum CharTwo CharTwo.OrbitOpen QuotAtlas TargetBridge TargetBridge.LRS
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K R S B T Y : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S] [CommRing B] [Algebra K B] [CommRing T] [Algebra K T]
    [TopologicalSpace Y] {P : LRS K Y} {U : Set R} {w : Test K U S} {p : Test K U B}
    {u : B →ₐ[K] T} {v : S →ₐ[K] T}

private theorem compatible_of_comp (u : B →ₐ[K] T) (g : Hom (Spec K B) P)
    {D : Type} [CommRing D] [Algebra K D] (l r : T →ₐ[K] D) (e : l.comp u = r.comp u) :
    (g.comp (Spec.map u)).comp (Spec.map l) = (g.comp (Spec.map u)).comp (Spec.map r) :=
  congrArg (Hom.comp g) (((Spec.chart K B).map_comp u l).trans
    ((congrArg Spec.map e).trans ((Spec.chart K B).map_comp u r).symm))

theorem pullback_descent (hf : FlatMap w.val)
    (cover : ∀ {D : Type} [CommRing D] [Algebra K D] (t : Test K U D),
      ∃ (E : Type) (_ : CommRing E) (_ : Algebra K E) (a : D →ₐ[K] E) (b : S →ₐ[K] E),
        Fppf a.toRingHom ∧ Cartesian w.val t.val a b)
    (c : Cartesian w.val p.val u v) (f : Hom (Spec K T) P) :
    (∃! g : Hom (Spec K B) P, g.comp (Spec.map u) = f) ↔
      ∀ {D : Type} [CommRing D] [Algebra K D] (l r : T →ₐ[K] D),
        l.comp u = r.comp u → f.comp (Spec.map l) = f.comp (Spec.map r) := by
  constructor
  · rintro ⟨g,rfl,_⟩
    exact fun l r e => compatible_of_comp u g l r e
  intro h
  let V : Set B := {1}
  have land (x : PrimeSpectrum B) : x ∈ zariski V :=
    fun hx => x.isPrime.one_notMem ((mem_zeroLocus _ _).mp hx (Set.mem_singleton _))
  let t : Test K V T := ⟨u,(covers_iff _ _).mpr fun _ => land _⟩
  have agree : Overlaps t f := h
  have lifts {D : Type} [CommRing D] [Algebra K D] (s : Test K V D) :
      ∃ (E : Type) (_ : CommRing E) (_ : Algebra K E) (a : D →ₐ[K] E) (b : T →ₐ[K] E),
        Fppf a.toRingHom ∧ Cartesian t.val s.val a b := by
    obtain ⟨E,_,_,a,b,ha,d⟩ := cover (push s.val p)
    obtain ⟨k,hk,_⟩ := pullback_side (p := s.val) c d
    exact ⟨E,_,_,a,k,ha,hk⟩
  obtain ⟨g,hg,uniq⟩ := agree.descend lifts (flat_cartesian hf c)
  let j := openSpec.sub K (zariski V)
  let i := openSpec.factor (Hom.ident (Spec K B)) land
  have ji : j.comp i = Hom.ident (Spec K B) := openSpec.sub_factor _ _
  have it : i.comp (Spec.map u) = asMap t := by
    apply (openSpec.sub_open K (zariski V)).mono
    exact (congrArg (fun k => Hom.comp k (Spec.map u)) ji).trans (asMap_sub t).symm
  refine ⟨g.comp i,(congrArg (Hom.comp g) it).trans hg,?_⟩
  intro g' e
  have eq := uniq (g'.comp j) ((congrArg (Hom.comp g') (asMap_sub t)).trans e)
  exact (congrArg (Hom.comp g') ji).symm.trans (congrArg (fun k => Hom.comp k i) eq)

variable {A : Type} [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {j : R →ₐ[K] A} {hc : Covers j (charts j)} {J : G.SubgroupEquations}
    {r : Test K (overGroup G (charts j)) B} {z : A ⊗[K] A →ₐ[K] T}

/-- The Cartesian models exist by pair_cover. The chosen model need not
come equipped with a separate flatness or covering proof. -/
theorem pair_pullback_descent (m : Homogeneous J (parameter G hc))
    (c : Cartesian (genericPair G hc).val r.val u z) (f : Hom (Spec K T) P) :
    (∃! g : Hom (Spec K B) P, g.comp (Spec.map u) = f) ↔
      ∀ {D : Type} [CommRing D] [Algebra K D] (l r : T →ₐ[K] D),
        l.comp u = r.comp u → f.comp (Spec.map l) = f.comp (Spec.map r) :=
  pullback_descent (w := genericPair G hc) (p := r)
    (flat_tensor (flat_of_cover hc) A) (pair_cover m) c f

theorem pair_pullback_detects_maps (m : Homogeneous J (parameter G hc))
    (c : Cartesian (genericPair G hc).val r.val u z) (P : LRS K Y) :
    Function.Injective (fun g : Hom (Spec K B) P => g.comp (Spec.map u)) := by
  intro f g e
  exact ((pair_pullback_descent m c (g.comp (Spec.map u))).mpr
    (fun l r h => compatible_of_comp u g l r h)).unique e rfl

#print axioms pullback_descent
#print axioms pair_pullback_descent
#print axioms pair_pullback_detects_maps

end
end EvePair
