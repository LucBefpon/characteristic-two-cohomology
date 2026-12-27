import RealizationFlows
import CharTwo.VertexTorusPrimitive

/-! # Toral matrices and both bracket spans are tangent to the corresponding subgroups -/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {L M : Type} [Field L] [AddCommGroup M] [Module L M] [Module.Finite L M]
  {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data}

namespace MatrixHull
variable {U : Subgroup (Module.End L M)ˣ} {J P : Subgroup ((group U).Point L)}
  {X Y : Module.End L M}

def directions (J : Subgroup ((group U).Point L)) : Submodule L (Module.End L M) :=
  (subgroupLie J).map (tangent U)

theorem directions_mono (h : P ≤ J) : directions P ≤ directions J :=
  Submodule.map_mono (fun _ hx _ hz => hx _ (fun _ hp => hz _ (h hp)))

theorem directions_br (hx : X ∈ directions J) (hy : Y ∈ directions J) :
    br X Y ∈ directions J := by
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨y,hy,rfl⟩ := hy
  exact ⟨_,subgroup_comm hx hy,tangent_comm U _ _⟩

theorem strict_le {R : Node d → Module.End L M} (h : ∀ i, R i ∈ directions J) :
    strict R ≤ directions J := by
  apply Submodule.span_le.mpr
  rintro _ ⟨_,hx⟩
  induction hx with
  | letter i => exact h i
  | more i _ ih => exact directions_br (h i) ih
end MatrixHull

namespace Operators
open MatrixHull
variable [CharZero L] (S : Operators d L M) {a : F.P}

theorem toral_matrix (y : F.Y) : S.H y ∈ directions S.T.τ.range := by
  obtain ⟨v,hv⟩ := S.T.cocharacter_velocity y
  refine ⟨v,hv.toral,S.eq_of_pure fun b x hx => ?_⟩
  apply Representation.dual_ext (K := L)
  intro f
  let l : Module.Dual L (Module.End L M) :=
    { toFun := fun X => f (X x)
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun _ _ => map_smul _ _ _ }
  have he : v.val.lin (entry S.group true l) = v.val.lin (f x • S.T.charLift b) := by
    apply S.T.tangent_restrict hv.toral
    intro t
    rw [entry_eval,S.on_T,map_smul,Torus.charLift_eval]
    change f ((S.torus t).val x) = _
    rw [S.torus_apply _ hx,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  change l (tangent S.group v) = _
  rw [tangent_apply,he,map_smul,← S.T.dChar_apply,hv.pairing,S.H_apply y hx,map_smul,
    smul_eq_mul,smul_eq_mul,mul_comm]

theorem rises (hp : d.PositiveHeights) (i : Node d) :
    (∀ x, curve (S.nil_rise i) (S.rise_mem i) x ∈ S.T.rising d.twiceRho) ∧
      S.rise i ∈ directions (S.T.rising d.twiceRho) :=
  S.curve_rising _ _ (S.rise_shift i) (hp _ (nodeRoot i))

theorem falls (hp : d.PositiveHeights) (i : Node d) :
    (∀ x, curve (S.nil_fall i) (S.fall_mem i) x ∈ S.T.rising (-d.twiceRho)) ∧
      S.fall i ∈ directions (S.T.rising (-d.twiceRho)) :=
  S.curve_rising _ _ (S.fall_shift i) (by
    rw [neg_pair,Torus.reverse_pair,neg_neg];exact hp _ (nodeRoot i))

theorem strict_plus (hp : d.PositiveHeights) :
    strict S.rise ≤ directions (S.T.rising d.twiceRho) :=
  strict_le (fun i => (S.rises hp i).2)

theorem strict_minus (hp : d.PositiveHeights) :
    strict S.fall ≤ directions (S.T.rising (-d.twiceRho)) :=
  strict_le (fun i => (S.falls hp i).2)

theorem brackets_split (hp : d.PositiveHeights) :
    S.space ≤ directions (S.T.half d.twiceRho) ⊔ directions (S.T.half (-d.twiceRho)) := by
  apply sup_le_sup _ ((S.strict_minus hp).trans (directions_mono (S.T.rising_half _)))
  refine sup_le ?_ ((S.strict_plus hp).trans (directions_mono (S.T.rising_half _)))
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  exact directions_mono (S.T.torus_half _) (S.toral_matrix y)

omit [Module.Finite L M] in
theorem toral_ne {y : F.Y} (hn : y ≠ 0) : S.H y ≠ 0 := by
  intro he
  apply hn
  funext i
  have hw (a : F.P) (x : M) (hx : x ≠ 0) (hp : PureWeight S.D a x) :
      Lattice.pair a y = 0 := by
    have h := S.H_apply y hp
    rw [he,LinearMap.zero_apply,eq_comm,smul_eq_zero] at h
    exact_mod_cast h.resolve_right hx
  obtain ⟨a,x,z,hx,hz,px,pz⟩ := S.full i
  have ht := hw _ z hz pz
  rw [add_pair,hw a x hx px,zero_add,Diagonal.unit_pair] at ht
  exact ht

omit [Module.Finite L M] in
theorem cross_ne (i : Node d) : S.H (d.coroot i.val) ≠ 0 := by
  apply S.toral_ne
  intro he
  have h := (d.reflection _ (nodeRoot i)).1
  rw [he,pair_zero] at h
  omega

omit [Module.Finite L M] in
theorem rise_ne (i : Node d) : S.rise i ≠ 0 := by
  intro he
  apply S.cross_ne i
  rw [← S.cross_self,he,br_eq,zero_mul,mul_zero,sub_self]

omit [Module.Finite L M] in
theorem fall_ne (i : Node d) : S.fall i ≠ 0 := by
  intro he
  apply S.cross_ne i
  rw [← S.cross_self,he,map_zero]

theorem realize_root [Infinite K] (hs : d.RootSupport) (hd : d.NoDouble) (ha : a ∈ d.roots) :
    ∃ v ∈ subgroupLie (S.T.rising d.twiceRho), v ≠ 0 ∧ S.T.Weight a v := by
  obtain ⟨i,u,hu,hw,_⟩ := S.fromSimple hs hd ha
  have hx := S.stable hu (S.positive_le (Nest.letter (R := S.rise) i).mem)
  have hm := S.positive_contribution hs.positive hx hw (hs.positive _ ha)
    (strict S.rise) (fun _ h _ => h.mem)
  obtain ⟨v,hv,h⟩ := S.strict_plus hs.positive hm
  refine ⟨v,hv,fun he => conj_ne u (S.rise_ne i) ?_,S.weight_iff.mpr (by rwa [h])⟩
  rw [← h,he,map_zero]

#print axioms brackets_split
#print axioms realize_root
end Operators
end PhaseTwo.Manuscript.Forms.Construction
