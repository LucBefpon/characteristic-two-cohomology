import SpringerPinRatios
import PhaseTwo.DerivedTorus

/-!
# The geometric derived torus in every characteristic

Characters annihilating the simple coroots are ratios of principal minors.
Clearing denominators in the translation law gives their value on the
closed commutator hull, including where the original quotient is undefined.
-/
noncomputable section
namespace SpringerDerivedTorus
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol CharTwo.PhaseTwo.AC
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo _root_.PhaseTwo.Manuscript.Forms _root_.PhaseTwo.ManuscriptSpringer
open _root_.PhaseTwo.ManuscriptPicard.Unipotent
open _root_.PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
open SpringerPinRatios
open scoped Classical commutatorElement
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 100000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P}
    {x y : G.Point K} {f h : A} {s t : Kˣ}

def Relative (f h : A) (x : G.Point K) (s : Kˣ) : Prop :=
  G.rightPull x f * h = algebraMap K A (s : K) * (G.rightPull x h * f)

theorem Relative.one (f h : A) : Relative f h (1 : G.Point K) 1 := by
  rw [Relative,rightPull_one,AlgHom.id_apply,AlgHom.id_apply,Units.val_one,map_one,one_mul,mul_comm]

theorem Relative.inv (hx : Relative f h x s) : Relative f h x⁻¹ s⁻¹ := by
  have e := congrArg (G.rightPull x⁻¹) hx
  rw [map_mul,map_mul,map_mul,AlgHom.commutes,←AlgHom.comp_apply,←AlgHom.comp_apply,
    ← rightPull_mul,inv_mul_cancel,rightPull_one,AlgHom.id_apply,AlgHom.id_apply] at e
  rw [Relative,mul_comm _ f,e,←mul_assoc,←map_mul,←Units.val_mul,inv_mul_cancel,Units.val_one,
    map_one,one_mul,mul_comm]

variable [IsDomain A]

theorem Relative.mul (hx : Relative f h x s) (hy : Relative f h y t) (hh : h ≠ 0) :
    Relative f h (x*y) (s*t) := by
  have e := congrArg (G.rightPull x) hy
  rw [map_mul,map_mul,map_mul,AlgHom.commutes,←AlgHom.comp_apply,←AlgHom.comp_apply,
    ←rightPull_mul] at e
  unfold Relative at hx ⊢
  rw [Units.val_mul,map_mul]
  apply mul_right_cancel₀ (Minor.right_ne x hh)
  calc
    _ = G.rightPull (x*y) f * G.rightPull x h * h := by ring
    _ = algebraMap K A (t : K) * G.rightPull (x*y) h * (G.rightPull x f * h) := by
      rw [e]; ring
    _ = _ := by rw [hx]; ring

def scalars (G : AffineGroup K A) (f : A) (hh : h ≠ 0) : Subgroup (G.Point K) where
  carrier := {x | ∃ s, Relative f h x s}
  one_mem' := ⟨1,Relative.one f h⟩
  mul_mem' := by
    rintro x y ⟨s,hx⟩ ⟨t,hy⟩
    exact ⟨_,hx.mul hy hh⟩
  inv_mem' := by
    rintro x ⟨s,hx⟩
    exact ⟨_,hx.inv⟩

def fixed (G : AffineGroup K A) (f : A) (hh : h ≠ 0) : Subgroup (G.Point K) where
  carrier := {x | Relative f h x 1}
  one_mem' := Relative.one f h
  mul_mem' := fun hx hy => by simpa only [Set.mem_ofPred_eq,one_mul] using Relative.mul hx hy hh
  inv_mem' := fun hx => by simpa only [Set.mem_ofPred_eq,inv_one] using Relative.inv hx

theorem commutator_fixes (hh : h ≠ 0) (hs : ∀ x : G.Point K, x ∈ scalars G f hh) :
    _root_.commutator (G.Point K) ≤ fixed G f hh := by
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  obtain ⟨s,hx⟩ := hs x
  obtain ⟨t,hy⟩ := hs y
  have e := (((hx.mul hy hh).mul hx.inv hh).mul hy.inv hh)
  rw [mul_right_comm s t, mul_inv_cancel,one_mul,mul_inv_cancel] at e
  rw [commutatorElement_def]
  exact e

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem all_scalars (g : Geometry d) (ha : restriction d a = 0)
    (hf : BigCell.Principal d (a+b) f) (hh : BigCell.Principal d b h) (x : G.Point K) :
    x ∈ scalars G f (principal_ne hh) := by
  obtain ⟨P⟩ := g.pins
  let S := scalars G f (principal_ne hh)
  apply Bruhat.simple_generate g P S _ _ x
  · intro y hy
    obtain ⟨_,⟨t,rfl⟩,u,hu,rfl⟩ := F.T.half_mem.mp hy
    apply S.mul_mem
    · refine ⟨character a t,?_⟩
      rw [Relative,right_torus g hf,right_torus g hh,character_add,Units.val_mul,
        Algebra.smul_def,Algebra.smul_def,map_mul]
      ring
    · refine ⟨1,?_⟩
      rw [Relative,right_upper g hf (rising_le g hu),right_upper g hh (rising_le g hu),
        Units.val_one,map_one,one_mul,mul_comm]
  intro c hc hi
  refine ⟨1,?_⟩
  rw [Relative,Units.val_one,map_one,one_mul]
  apply sub_eq_zero.mp
  apply sample_dense g hc hi (P c hc)
  intro y t z u hs
  obtain ⟨ef,ef₀,_⟩ := hs.2 _ _ hf
  obtain ⟨eh,eh₀,_⟩ := hs.2 _ _ hh
  have e := relative_value (d := d) (a := c) (z := z) ef eh ef₀ eh₀
  have h₀ : Lattice.pair a (d.coroot c) = 0 := congrFun ha (⟨c,hi⟩ : Node d)
  rw [map_sub,e,h₀,zpow_zero,Units.val_one,mul_one,sub_self]

theorem equal_on_commutator (g : Geometry d) (ha : restriction d a = 0)
    (hf : BigCell.Principal d (a+b) f) (hh : BigCell.Principal d b h)
    (hx : x ∈ _root_.commutator (G.Point K)) : x.eval f = x.eval h := by
  have he : Relative f h x 1 := commutator_fixes (principal_ne hh) (all_scalars g ha hf hh) hx
  have e := congrArg (1 : G.Point K).eval he
  rw [Units.val_one,map_one,one_mul,map_mul,map_mul,eval_translate,eval_translate,one_mul,
    hf.one,hh.one,mul_one,mul_one] at e
  exact e

theorem torus_kernel (g : Geometry d) {t : TorusPoints K F.rank}
    (ht : F.T.τ t ∈ (Hull.embed (_root_.commutator (G.Point K))).range)
    (a : F.P) (ha : restriction d a = 0) : character a t = 1 := by
  obtain ⟨b,⟨f,hf⟩,⟨h,hh⟩⟩ := BigCell.ratio g a
  have he : (Hull.incl (_root_.commutator (G.Point K))).pull (f-h) = 0 := by
    rw [Hull.pull,Hull.zero_iff]
    intro x hx
    rw [map_sub,equal_on_commutator g ha hf hh hx,sub_self]
  have h₀ : (F.T.τ t).eval (f-h) = 0 := by
    obtain ⟨x,hx⟩ := ht
    rw [←hx,Hull.embed,Hom.point_eval,he,map_zero]
  have hf' := hf _ (BigCell.lower d).one_mem t _ (upper d).one_mem
  have hh' := hh _ (BigCell.lower d).one_mem t _ (upper d).one_mem
  rw [one_mul,mul_one] at hf' hh'
  rw [map_sub,hf',hh',sub_eq_zero] at h₀
  have e : character (a+b) t = character b t := Units.ext h₀
  rwa [character_add,mul_eq_right] at e

theorem restriction_injective (g : Geometry d) (hp : _root_.commutator (G.Point K) = ⊤) :
    Function.Injective (restriction d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  by_contra hn
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hn
  rw [character_zero] at ht
  apply ht
  apply torus_kernel g _ a ha
  rw [Hull.embed_range]
  exact Hull.le _ (by rw [hp]; exact Subgroup.mem_top _)

theorem coroot_points (g : Geometry d) (hp : _root_.commutator (G.Point K) = ⊤) :
    Function.Surjective (corootProduct d K) := by
  intro t
  apply Derived.solve_torus g.support
  intro a ha
  rw [restriction_injective g hp (ha.trans (map_zero _).symm),character_zero]

omit [Algebra.FiniteType K A] [IsDomain A] in
theorem simple_mem (q : Pin d a) (ha : a ∈ d.roots) (z : Kˣ) :
    F.T.τ (cocharacter (d.coroot a) z) ∈ _root_.commutator (G.Point K) := by
  let S := _root_.commutator (G.Point K)
  have hn : a ≠ 0 := ((d.positive a).mp ha).1
  have hp (u : K) : q.plus.u u ∈ S := Derived.parameter_mem q.plus hn u
  have hm (u : K) : q.minus.u u ∈ S := Derived.parameter_mem q.minus (neg_ne_zero.mpr hn) u
  have hw : q.n ∈ S := by rw [q.word]; exact S.mul_mem (S.mul_mem (hp _) (hm _)) (hp _)
  have h := hm z
  rw [q.gauss] at h
  exact (S.mul_mem_cancel_left (S.mul_mem (hp _) hw)).mp ((S.mul_mem_cancel_right (hp _)).mp h)

theorem product_mem (g : Geometry d) (z : Node d → Kˣ) :
    F.T.τ (corootProduct d K z) ∈ _root_.commutator (G.Point K) := by
  obtain ⟨P⟩ := g.pins
  have ht : corootProduct d K z = ∏ i : Node d, cocharacter (d.coroot i.val) (z i) := by
    funext j
    rw [Finset.prod_apply]
    rfl
  rw [ht]
  apply Subgroup.prod_mem ((_root_.commutator (G.Point K)).comap F.T.τ)
  intro i _
  exact simple_mem (P _ (node_root i)) (node_root i) _

theorem torus_sup (g : Geometry d) :
    F.T.τ.range ⊔ _root_.commutator (G.Point K) = ⊤ := by
  refine top_unique fun x _ => Bruhat.generate g _ le_sup_left ?_ x
  intro a ha q t
  have hn : a ≠ 0 := by
    rcases (d.mem_signedRoots _).mp ha with h|h
    · exact ((d.positive _).mp h).1
    exact neg_ne_zero.mp ((d.positive _).mp h).1
  exact (show _root_.commutator (G.Point K) ≤ F.T.τ.range ⊔ _ from le_sup_right)
    (Derived.parameter_mem q hn t)

theorem derived_range (g : Geometry d) :
    ((Hull.incl (_root_.commutator (G.Point K))).point (R := K)).range =
      _root_.commutator (G.Point K) := by
  let S := _root_.commutator (G.Point K)
  have he : S ≤ (Hull.embed S).range := by rw [Hull.embed_range]; exact Hull.le _
  refine le_antisymm ?_ he
  intro x hx
  obtain ⟨_,⟨t,rfl⟩,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
    (show x ∈ F.T.τ.range ⊔ S by rw [show F.T.τ.range ⊔ S = ⊤ from torus_sup g]; exact Subgroup.mem_top _)
  have ht : F.T.τ t ∈ (Hull.embed S).range :=
    ((Hull.embed S).range.mul_mem_cancel_right (he hz)).mp hx
  obtain ⟨u,hu⟩ := Derived.solve_torus g.support t (torus_kernel g ht)
  rw [←hu]
  exact S.mul_mem (product_mem g u) hz

#print axioms torus_kernel
#print axioms restriction_injective
#print axioms coroot_points
#print axioms derived_range

end SpringerDerivedTorus
