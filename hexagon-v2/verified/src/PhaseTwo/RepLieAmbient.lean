import PhaseTwo.RepLieData

/-!
# The ambient polynomial change of variables on the Lie side
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup.OrbitRank Module
variable {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    {ι : Type} {x : R →ₐ[K] K} {v : ι → tangentSpace x}
    {f g : (R →ₐ[K] K) → V} {df dg : ι → V}

open CharTwo.AffineGroup CharTwo.Local
variable [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {y : G.lie} {hy : G.rsq y = 0}

variable (s : LieSlice hy W) (m : LieMotion y)


abbrev LieSpace (y : G.lie) (W : Type) := orbitImage y × W × orbitImage y

def adSection (hy : G.rsq y = 0) : orbitImage y →ₗ[K] G.lie :=
  (G.centralizerOperator y hy).inverse

theorem adSection_ad (u : orbitImage y) : G.model.ad y (adSection hy u) = u.val :=
  (G.centralizerOperator y hy).δ_inverse _

def lieLinear : LieSpace y W →ₗ[K] G.lie :=
  (orbitImage y).subtype.coprod (s.rep.coprod (adSection hy))

theorem lieLinear_apply (u : orbitImage y) (w : W) (v : orbitImage y) :
    lieLinear s (u,w,v) = u.val + (s.rep w + adSection hy v) := rfl

theorem lieLinear_ad (u : orbitImage y) (w : W) (v : orbitImage y) :
    G.model.ad y (lieLinear s (u,w,v)) = v.val := by
  have hu : G.model.ad y u.val = 0 := (G.centralizerOperator y hy).image_le u.property
  rw [lieLinear_apply,map_add,map_add,adSection_ad,hu,s.ker,zero_add,zero_add]

theorem lieLinear_bijective : Function.Bijective (lieLinear s) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨u,w,v⟩ h
    have hv : v = 0 := Subtype.ext ((lieLinear_ad s u w v).symm.trans
      ((congrArg (G.model.ad y) h).trans (map_zero _)))
    subst v
    rw [lieLinear_apply,map_zero,add_zero] at h
    have hw : w = 0 := s.disj w (by
      rw [add_eq_zero_iff_neg_eq.mp h |>.symm]
      exact (orbitImage y).neg_mem u.property)
    subst w
    rw [map_zero,add_zero] at h
    have hu : u = 0 := Subtype.ext h
    subst u
    rfl
  intro a
  let v := (G.model.ad y).rangeRestrict a
  have hm : a - adSection hy v ∈ LinearMap.ker (G.model.ad y) := by
    rw [LinearMap.mem_ker,map_sub,adSection_ad,sub_eq_zero]
    rfl
  obtain ⟨u,hu,_,⟨w,rfl⟩,he⟩ := Submodule.mem_sup.mp (s.gen hm)
  refine ⟨(⟨u,hu⟩,w,v),?_⟩
  rw [lieLinear_apply,← add_assoc]
  exact (congrArg (· + adSection hy v) he).trans (sub_add_cancel _ _)

def lieAmbient (z : LieSpace y W) : G.lie :=
  m.move z.1 (s.lift z.2.1 + adSection hy z.2.2)

def lieTest (z : LieSpace y W) : W × orbitImage y →ₗ[K] G.lie :=
  (m.scale z.1)^2 • (s.equation z.2.1).coprod
    (((squarePair G (adSection hy z.2.2)) + G.model.ad (s.lift z.2.1)).comp (adSection hy))

theorem lieTest_apply (u : orbitImage y) (w : W) (v : orbitImage y) (a : W)
    (b : orbitImage y) :
    lieTest s m (u,w,v) (a,b) = (m.scale u)^2 • (s.equation w a +
      (squarePair G (adSection hy v) (adSection hy b) + G.model.ad (s.lift w) (adSection hy b))) :=
  rfl

theorem lieTest_zero : Function.Injective (lieTest s m 0) := by
  have hz (a : W) (b : orbitImage y) :
      lieTest s m 0 (a,b) = lieLinear s (b,a,0) := by
    change lieTest s m (0,0,0) (a,b) = _
    rw [lieTest_apply,m.scale_zero,one_pow,one_smul,map_zero,map_zero,
      LinearMap.zero_apply,zero_add,s.lift_zero,s.eq_zero,adSection_ad,lieLinear_apply,
      map_zero,add_zero,add_comm]
  rintro ⟨a,b⟩ ⟨a',b'⟩ he
  rw [hz,hz] at he
  have h := (lieLinear_bijective s).1 he
  exact Prod.ext (congrArg (fun z => z.2.1) h) (congrArg Prod.fst h)

theorem lieTest_eq (z : LieSpace y W) :
    G.rsq (lieAmbient s m z) = 0 ↔ lieTest s m z (s.sq z.2.1,z.2.2) = 0 := by
  obtain ⟨u,w,v⟩ := z
  obtain ⟨g,hg⟩ := m.orbit u
  change G.rsq (m.move u (s.lift w + adSection hy v)) = 0 ↔
    lieTest s m (u,w,v) (s.sq w,v) = 0
  rw [hg,lie_square_smul,localAd_sq,← map_smul,
    map_eq_zero_iff (localAd g) (localAdEquiv g).injective,
    lieTest_apply,squarePair_diag,lie_square_sum,s.square,add_assoc]


end PhaseTwo.Rep
