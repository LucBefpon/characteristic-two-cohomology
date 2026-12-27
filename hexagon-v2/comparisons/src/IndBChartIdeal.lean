import IndBQuotient
import IndBIdeals
import IndBStableOpen

/-!
Descent of the open ideals from G to the fppf quotient. For every
affine test flag, the inverse image of each translated cell is cut out
by an open ideal in the actual test ring. The construction commutes
with arbitrary change of ring.
-/
noncomputable section
namespace IndB.Cell
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K A B C R S T : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  {G : AffineGroup K A} {U : AffineGroup K C} {D : AffineGroup K B}
  {i : U.Hom G} {j : D.Hom G} (hj : j.ClosedImmersion) (h : OpenCell i j)
  (t : G.Point K)

theorem map_twice (f : R →ₐ[K] S) (k : S →ₐ[K] T) (I : Ideal R) :
    (I.map f.toRingHom).map k.toRingHom = I.map (k.comp f).toRingHom :=
  Ideal.map_map _ _

def raw (i : U.Hom G) (j : D.Hom G) (t : G.Point K) (g : G.Point R) :=
  testIdeal i j ((base R t)⁻¹*g)

theorem raw_extend (i : U.Hom G) (j : D.Hom G) (f : R →ₐ[K] S) (g : G.Point R) :
    raw i j t (Point.extend f g) = (raw i j t g).map f.toRingHom := by
  rw [raw,raw,←testIdeal_extend,map_mul,map_inv,extend_base]

include h in
theorem raw_eq {x y : G.Point R} (e : flag hj x = flag hj y) :
    raw i j t x = raw i j t y := by
  obtain ⟨b,rfl⟩ := (flag_eq hj x y).mp e
  rw [raw,raw,←mul_assoc,←map_inv,h.shift]

variable (i) in
def Defines (q : FlagSpace hj R) (I : Ideal R) : Prop :=
  ∀ {S : Type} [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (g : G.Point S),
    q.res f = flag hj g → I.map f.toRingHom = raw i j t g

include h in
theorem exists_ideal (q : FlagSpace hj R) : ∃! I : Ideal R, Defines i hj t q I := by
  obtain ⟨S,_,_,l,hl,x,hx⟩ := q.represented
  change G.Point S at x
  change q.res l = flag hj x at hx
  let I := raw i j t x
  have agree {T : Type} [CommRing T] [Algebra K T] (u v : S →ₐ[K] T)
      (e : u.comp l = v.comp l) : I.map u.toRingHom = I.map v.toRingHom := by
    unfold I
    rw [←raw_extend,←raw_extend]
    apply raw_eq hj h
    rw [←flag_res,←flag_res,←hx,Presentation.Space.res_comp,Presentation.Space.res_comp,e]
  let J := I.comap l.toRingHom
  have he : J.map l.toRingHom = I := Ideals.descend hl I agree
  refine ⟨J,?_,fun L hL => Ideals.map_injective hl ((hL l x hx).trans he.symm)⟩
  intro T _ _ f y hy
  obtain ⟨V,_,_,u,v,hu,hv⟩ := PhaseTwo.Rep.fppf_square hl f
  apply Ideals.map_injective hu
  rw [map_twice,hv.square,←map_twice,he,←raw_extend]
  rw [←raw_extend]
  apply raw_eq hj h
  rw [←flag_res,←flag_res,←hy,←hx,Presentation.Space.res_comp,Presentation.Space.res_comp,hv.square]

def chartIdeal (q : FlagSpace hj R) : Ideal R := (exists_ideal hj h t q).choose

theorem chartIdeal_lift (q : FlagSpace hj R) (f : R →ₐ[K] S) (g : G.Point S)
    (e : q.res f = flag hj g) :
    (chartIdeal hj h t q).map f.toRingHom = raw i j t g :=
  (exists_ideal hj h t q).choose_spec.1 f g e

theorem chartIdeal_flag (g : G.Point R) :
    chartIdeal hj h t (flag hj g) = raw i j t g := by
  have e := chartIdeal_lift hj h t (flag hj g) (AlgHom.id K R) g rfl
  exact (Ideal.map_id _).symm.trans e

theorem chartIdeal_map (q : FlagSpace hj R) (f : R →ₐ[K] S) :
    chartIdeal hj h t (q.res f) = (chartIdeal hj h t q).map f.toRingHom := by
  symm
  apply (exists_ideal hj h t (q.res f)).choose_spec.2
  intro T _ _ v y hy
  rw [map_twice]
  exact chartIdeal_lift hj h t q (v.comp f) y hy

theorem cover [IsAlgClosed K] [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    [Algebra.FiniteType K A] :
    ∃ L : Finset (G.Point K), ∀ {R : Type} [CommRing R] [Algebra K R] (q : FlagSpace hj R),
      (⨆ t ∈ L, chartIdeal hj h t q) = ⊤ := by
  obtain ⟨L,hL⟩ := h.finitely_many
  refine ⟨L,?_⟩
  intro R _ _ q
  obtain ⟨S,_,_,f,hf,g,hg⟩ := q.represented
  change G.Point S at g
  apply Ideals.map_injective hf
  rw [Ideal.map_top,Ideal.map_iSup]
  simp only [Ideal.map_iSup,←chartIdeal_map,hg]
  change (⨆ t ∈ L, chartIdeal hj h t (flag hj g)) = ⊤
  simp only [chartIdeal_flag,raw]
  exact hL g

#print axioms chartIdeal_map
#print axioms cover
end IndB.Cell
