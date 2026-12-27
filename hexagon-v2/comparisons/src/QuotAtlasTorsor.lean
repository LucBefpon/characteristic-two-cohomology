import QuotAtlasCosets
import CharTwo.VertexOrbitOpenAction

/-! The two projections in the torsor identity are computed on all
affine test rings, using the subgroup scheme specified by its ideal. -/
namespace QuotAtlas
open CharTwo CharTwo.AffineGroup CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K A S T : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {J : G.SubgroupEquations} {P Q : Target K}
    {π : Morphism (groupFunctor G) P}

abbrev Relation (π : Morphism (groupFunctor G) P) (S : Type) [CommRing S] [Algebra K S] :=
  {x : G.Point S × G.Point S // π.app x.1 = π.app x.2}

def changeRelation (l : S →ₐ[K] T) (p : Relation π S) : Relation π T :=
  ⟨(Point.extend l p.val.1,Point.extend l p.val.2),(π.nat l p.val.1).symm.trans
    ((congrArg (P.map l) p.property).trans (π.nat l p.val.2))⟩

def pairOf (h : Homogeneous J π) (S : Type) [CommRing S] [Algebra K S]
    (x : G.Point S × J.scheme.Point S) : Relation π S :=
  ⟨(x.1,x.1 * J.incl.point x.2),(h.invariant _ _ (by rw [←J.range]; exact ⟨x.2,rfl⟩)).symm⟩

theorem pair_bijective (h : Homogeneous J π) : Function.Bijective (pairOf h S) := by
  constructor
  · rintro ⟨a,b⟩ ⟨g,k⟩ he
    have hf : a = g := congrArg (fun x => x.val.1) he
    subst g
    have hs : a * J.incl.point b = a * J.incl.point k := congrArg (fun x => x.val.2) he
    exact Prod.ext rfl (J.immersion.injective (mul_left_cancel hs))
  rintro ⟨⟨g,k⟩,he⟩
  have hm : g⁻¹ * k ∈ J.points S := (h.fibers g k).mp he
  rw [←J.range] at hm
  obtain ⟨c,hc⟩ := hm
  exact ⟨(g,c),Subtype.ext (Prod.ext rfl ((congrArg (g * ·) hc).trans (mul_inv_cancel_left g k)))⟩

def torsor (h : Homogeneous J π) (S : Type) [CommRing S] [Algebra K S] :
    G.Point S × J.scheme.Point S ≃ Relation π S :=
  Equiv.ofBijective _ (pair_bijective h)

theorem torsor_natural (h : Homogeneous J π) (l : S →ₐ[K] T)
    (x : G.Point S × J.scheme.Point S) :
    changeRelation l (torsor h S x) =
      torsor h T (Point.extend l x.1,Point.extend l x.2) :=
  Subtype.ext (Prod.ext rfl (map_mul (Point.extend l) x.1 (J.incl.point x.2)))

theorem coset_translate (h : Homogeneous J π) (g k : G.Point S) :
    h.act g (cosetPoint h S (QuotientGroup.mk k)) = cosetPoint h S (QuotientGroup.mk (g*k)) :=
  h.act_map g k

/-- A literal interface with presheaf cosets. All assertions here are
outputs of the construction. -/
def CosetModel (J : G.SubgroupEquations) (π : Morphism (groupFunctor G) P) : Prop :=
  ∃ h : Homogeneous J π,
    (∀ (S : Type) [CommRing S] [Algebra K S], Function.Injective (cosetPoint h S)) ∧
    (∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosed L], Function.Bijective (cosetPoint h L)) ∧
    (∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T] (l : S →ₐ[K] T) x,
      P.map l (cosetPoint h S x) = cosetPoint h T (cosetMap J l x)) ∧
    (∀ {S : Type} [CommRing S] [Algebra K S] (p : P.obj S),
      ∃ (T : Type) (_ : CommRing T) (_ : Algebra K T) (l : S →ₐ[K] T) (x : Cosets J T),
        Fppf l.toRingHom ∧ P.map l p = cosetPoint h T x) ∧
    (∀ {S : Type} [CommRing S] [Algebra K S] (g k : G.Point S),
      h.act g (cosetPoint h S (QuotientGroup.mk k)) = cosetPoint h S (QuotientGroup.mk (g*k))) ∧
    (∀ {S : Type} [CommRing S] [Algebra K S] (x : G.Point S × J.scheme.Point S),
      (torsor h S x).val = (x.1,x.1 * J.incl.point x.2)) ∧
    (∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
      (l : S →ₐ[K] T) (x : G.Point S × J.scheme.Point S), changeRelation l (torsor h S x) =
        torsor h T (Point.extend l x.1,Point.extend l x.2)) ∧
    ∀ (Q : Target K) (φ : ∀ (S : Type) [CommRing S] [Algebra K S], Cosets J S → Q.obj S),
      (∀ {S T : Type} [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
        (l : S →ₐ[K] T) (x : Cosets J S), Q.map l (φ S x) = φ T (cosetMap J l x)) →
      ∃! f : Morphism P Q, ∀ {S : Type} [CommRing S] [Algebra K S] (x : Cosets J S),
        f.app (cosetPoint h S x) = φ S x

theorem coset_model (h : Homogeneous J π) : CosetModel J π :=
  ⟨h,fun _ _ _ => cosetPoint_injective h,fun L _ _ _ => cosetPoint_geometric h L,
    fun l x => cosetPoint_natural h l x,fun p => cosetPoint_local h p,
    fun g k => coset_translate h g k,fun _ => rfl,fun l x => torsor_natural h l x,
    fun _ φ nat => cosetPoint_universal h φ nat⟩

#print axioms pair_bijective
#print axioms torsor_natural
#print axioms coset_model

end
end QuotAtlas
