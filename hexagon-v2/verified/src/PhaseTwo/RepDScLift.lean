import PhaseTwo.RepDConnectedLift

/-!
# Lifting the simply connected coroot torus

Any central isogeny onto the derived group lifts the full product of
simple coroots as a homomorphism from a split torus. The source torus
has a coordinate for every simple root, including the rank zero case.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.PhaseTwo.AC CharTwo.Symbol
open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Derived
open scoped commutatorElement
set_option autoImplicit false
set_option maxHeartbeats 910000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a : F.P} {Y : AffineGroup K B}
    {ρ : Y.Hom (Hull.scheme (_root_.commutator (G.Point K)))}

variable [Algebra.FiniteType K A] [Algebra.FiniteType K B] [CharP K 2] [IsAlgClosed K]
    {R : Type} [CommRing R] [Algebra K R]

theorem sc_family (red : G.Reductive) (d : F.Data) (hρ : CentralIsogeny ρ)
    (z : Node d → Rˣ) :
    ∃ x : Y.Point R, ∀ f : R →ₐ[K] K,
      liftEval ρ f x = scTorusMap d K (fun i => Units.map f.toRingHom.toMonoidHom (z i)) := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let p := rank.rootGroups hd
  let P : Y.Point R →* ((R →ₐ[K] K) → G.Point K) :=
    { toFun := fun x f => liftEval ρ f x
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _ }
  let Q : ((R →ₐ[K] K) → TorusPoints K F.rank) →* ((R →ₐ[K] K) → G.Point K) :=
    { toFun := fun t f => F.T.τ (t f)
      map_one' := funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => map_mul _ _ _ }
  let v : Node d → (R →ₐ[K] K) → TorusPoints K F.rank := fun i f =>
    cocharacter (d.coroot i.val) (Units.map f.toRingHom.toMonoidHom (z i))
  have hm : ∏ i, v i ∈ P.range.comap Q := by
    apply Subgroup.prod_mem
    intro i _
    obtain ⟨x,hx⟩ := coroot_lift hρ (p.root _ (node_root i)) (node_root i) (z i)
    exact ⟨x,funext hx⟩
  obtain ⟨x,hx⟩ := hm
  refine ⟨x,fun f => ?_⟩
  have ht : (∏ i, v i) f = corootProduct d K
      (fun i => Units.map f.toRingHom.toMonoidHom (z i)) := by
    funext j
    rw [Finset.prod_apply,Finset.prod_apply]
    rfl
  rw [scTorusMap,MonoidHom.comp_apply,F.T.splitMap_ground,← ht]
  exact congrFun hx f

open SplitMap
variable {r : ℕ}

omit [Algebra.FiniteType K A] [Algebra.FiniteType K B] [CharP K 2] in
theorem sc_family_extend (d : F.Data) (e : Node d → Fin r)
    (x : Y.Point (Laurent K r))
    (hx : ∀ t : Fin r → Kˣ, liftEval ρ (eval K t) x = scTorusMap d K (t ∘ e))
    (t : Fin r → Rˣ) :
    (Hull.incl _).point (ρ.point (Point.extend (eval K t) x)) = scTorusMap d R (t ∘ e) := by
  have he : (Hull.incl _).point (ρ.point x) = scTorusMap d (Laurent K r) (universal K r ∘ e) := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    apply laurent_ext
    intro u
    change (liftEval ρ (eval K u) x).eval a =
      (Point.extend (eval K u) (scTorusMap d (Laurent K r) (universal K r ∘ e))).eval a
    rw [hx,scTorusMap_natural]
    exact congrArg (fun z => (scTorusMap d K z).eval a)
      (funext fun i => (congrFun (tuple_eval u) (e i)).symm)
  change Point.extend (eval K t) ((Hull.incl _).point (ρ.point x)) = _
  rw [he,scTorusMap_natural]
  exact congrArg (scTorusMap d R) (funext fun i => congrFun (tuple_eval t) (e i))

theorem sc_lift (red : G.Reductive) (d : F.Data) (hρ : CentralIsogeny ρ) :
    ∃ s : Y.SplitMap (Fintype.card (Node d)), ∀ t : Fin (Fintype.card (Node d)) → Kˣ,
      (Hull.incl _).point (ρ.point (s.hom K t)) =
        scTorusMap d K (t ∘ Fintype.equivFin (Node d)) := by
  let r := Fintype.card (Node d)
  let e := Fintype.equivFin (Node d)
  let M := Laurent K r
  obtain ⟨x,hx⟩ := sc_family red d hρ (universal K r ∘ e)
  have he (t : Fin r → Kˣ) : liftEval ρ (eval K t) x = scTorusMap d K (t ∘ e) := by
    rw [hx]
    exact congrArg (scTorusMap d K) (funext fun i => congrFun (tuple_eval t) (e i))
  let u := Point.extend (eval K (1 : Fin r → Kˣ)) x
  let y := x * (base M u)⁻¹
  have h₁ : Point.extend (eval K (1 : Fin r → Kˣ)) y = 1 := by
    rw [show y = _ from rfl,map_mul,map_inv,extend_base]
    exact mul_inv_cancel u
  have hy (t : Fin r → Kˣ) : liftEval ρ (eval K t) y = scTorusMap d K (t ∘ e) := by
    have ho : liftEval ρ (eval K t) (base M u) = 1 := by
      change (Hull.incl _).point (ρ.point (Point.extend (eval K t) (base M u))) = _
      rw [extend_base]
      exact (he 1).trans (map_one (scTorusMap d K))
    rw [show y = _ from rfl,map_mul,map_inv,he,ho,inv_one,mul_one]
  have hm (S : Type) [CommRing S] [Algebra K S] (a b : Fin r → Sˣ) :
      ρ.point (Point.extend (eval K (a*b)) y) =
      ρ.point (Point.extend (eval K a) y * Point.extend (eval K b) y) := by
    apply Hull.point_inj
    rw [sc_family_extend d e y hy (a*b),map_mul ρ.point (Point.extend (eval K a) y) _,
      map_mul (Hull.incl _).point (ρ.point (Point.extend (eval K a) y)) _,
      sc_family_extend d e y hy a,sc_family_extend d e y hy b,← map_mul]
    rfl
  let s : Y.SplitMap r :=
    { hom := fun S _ _ =>
        { toFun := fun t => Point.extend (eval K t) y
          map_one' := by
            have hh := ltorus_mul hρ y h₁ hm (R := S) 1 1
            rw [one_mul] at hh
            exact (mul_left_cancel (hh.symm.trans (mul_one _).symm))
          map_mul' := ltorus_mul hρ y h₁ hm }
      natural := fun f t => ltorus_extend y f t }
  exact ⟨s,hy⟩

end PhaseTwo.Rep
