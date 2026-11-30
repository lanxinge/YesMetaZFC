import YesMetaZFC.SetTheory.Stationary.SingleTowerCollapse

/-! # 单塔的不同秩坍塌对同一原始元素取同值 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (Z : M.Models ZF) (ZE : E.Models ZF)
variable {P R : M.Domain} {G : M.Domain → Prop}
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G) (e : M.Domain → E.Domain)
local notation "N" => ft_structure_l Z order generic

include ZE in
/-- 通过同一张地面代表图，把较小商送到较大秩坍塌。前驱齐全使所得图满足较小商的递归方程。 -/
theorem ct_collapse_coherent_l {W W' : M.Domain} (sub : M.MemberSubset W W')
    {A q C L U f A' q' C' L' U' f' : E.Domain}
    (qu : Fe_quotient_d Z (G := G) e W A q C L) (is : Wc_iso_d C L U f)
    (qu' : Fe_quotient_d Z (G := G) e W' A' q' C' L') (is' : Wc_iso_d C' L' U' f')
    {J : (N).Domain} (tr : (N).TransitiveSet J)
    (back : ∀ a, E.mem a C → ∃ p, (N).mem p J ∧ Fe_corresponds_d Z order generic e W q p a)
    (onto : ∀ p, (N).mem p J → ∃ a, Fe_corresponds_d Z order generic e W q p a)
    {p : (N).Domain} {x y : E.Domain}
    (px : Fe_collapse_d Z order generic e W q f p x)
    (py : Fe_collapse_d Z order generic e W' q' f' p y) : x = y := by
  let η : Env E 3 := ⟨fun i => [q,q',f'].get i,fun _ => q⟩
  let φ : BinarySchema 3 := { code := closedₛ set[5] ⟪∃ t d,
    ⌜rd_entry0_m⌝ₚ(t,⌜(.bound 1 : Term 5)⌝ₛ,⌜(.bound 2 : Term 5)⌝ₛ) ∧
    ⌜rd_entry0_m⌝ₚ(t,d,⌜(.bound 3 : Term 5)⌝ₛ) ∧
    ⌜rd_entry0_m⌝ₚ(d,⌜(.newest : Term 5)⌝ₛ,⌜(.bound 4 : Term 5)⌝ₛ)⟫ }
  have sat a z : φ.denote η a z ↔ ∃ t d, Rd_entry_d t a q ∧ Rd_entry_d t d q' ∧ Rd_entry_d d z f' := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l ZE.1,Definitional.Term.eval_weaken]
    rfl
  have decode {a z} (h : φ.denote η a z) :
      ∃ p, Fe_corresponds_d Z order generic e W q p a ∧ Fe_collapse_d Z order generic e W' q' f' p z := by
    obtain ⟨t,d,ta,td,dz⟩ := (sat _ _).mp h
    obtain ⟨r,hr,rfl⟩ := (qu.representatives t).mp (qu.function.bound_l ta).1
    have hr' : Fe_bounded_d Z W' r := ⟨sub _ hr.1,hr.2.mono_target_l sub⟩
    exact ⟨_,⟨r,hr,rfl,ta⟩,d,⟨r,hr',rfl,td⟩,dz⟩
  have encode {a z p} (pa : Fe_corresponds_d Z order generic e W q p a)
      (pz : Fe_collapse_d Z order generic e W' q' f' p z) : φ.denote η a z := by
    obtain ⟨r,hr,rfl,ra⟩ := pa
    obtain ⟨d,pd,dz⟩ := pz
    have hr' : Fe_bounded_d Z W' r := ⟨sub _ hr.1,hr.2.mono_target_l sub⟩
    obtain ⟨b,_,rb⟩ := qu'.function.2.1 (e r.graph) ((qu'.representatives _).mpr ⟨r,hr',rfl⟩)
    have br : Fe_corresponds_d Z order generic e W' q' _ b := ⟨r,hr',rfl,rb⟩
    have eq := (br.equality_l Z order generic qu' pd).mp rfl
    exact (sat _ _).mpr ⟨_,d,ra,eq ▸ rb,dz⟩
  obtain ⟨K,kFn,kLaw⟩ := ZF.exists_setFunctionFromTo_of_denote ZE (kp_pair_l (ZF.modelsKP ZE)) φ η
    (source := C) (target := U')
    (fun a ha => by
      obtain ⟨p,_,r,hr,rfl,ra⟩ := back a ha
      have hr' : Fe_bounded_d Z W' r := ⟨sub _ hr.1,hr.2.mono_target_l sub⟩
      obtain ⟨b,hb,rb⟩ := qu'.function.2.1 (e r.graph) ((qu'.representatives _).mpr ⟨r,hr',rfl⟩)
      obtain ⟨z,_,bz⟩ := is'.function.2.1 b hb
      exact ⟨z,(sat _ _).mpr ⟨_,b,ra,rb,bz⟩⟩)
    (fun a _ x y ax ay => by
      obtain ⟨p,pa,px⟩ := decode ax
      obtain ⟨r,ra,ry⟩ := decode ay
      exact (px.equality_l Z order generic qu' is' ry).mp ((pa.equality_l Z order generic qu ra).mpr rfl))
    (fun a _ _ az => by
      obtain ⟨_,_,pz⟩ := decode az
      exact pz.target_l Z order generic is')
  have k := fn0_of_function_l (ZF.modelsKP ZE) kFn
  have eqn (a z : E.Domain) (az : Rd_entry_d a z K) (w : E.Domain) :
      E.mem w z ↔ ∃ b, E.mem b C ∧ Rd_entry_d b a L ∧ Rd_entry_d b w K := by
    obtain ⟨p,hp,pa⟩ := back a (k.bound_l az).1
    obtain ⟨s,sa,sz⟩ := decode ((kLaw a z).mp az).2
    have pz : Fe_collapse_d Z order generic e W' q' f' p z :=
      ((sa.equality_l Z order generic qu pa).mpr rfl) ▸ sz
    constructor
    · intro wz
      have hwU := is'.transitive z (k.bound_l az).2 w wz
      obtain ⟨d,_,dw⟩ := is'.onto w hwU
      obtain ⟨t,td⟩ := (qu'.range d).mp (is'.function.bound_l dw).1
      obtain ⟨r,hr,rfl⟩ := (qu'.representatives t).mp (qu'.function.bound_l td).1
      have rw : Fe_collapse_d Z order generic e W' q' f' (ft_class_l Z order generic r) w :=
        ⟨d,⟨r,hr,rfl,td⟩,dw⟩
      have rp := (rw.member_l Z order generic qu' is' pz).mpr wz
      obtain ⟨b,rb⟩ := onto _ (tr p hp _ rp)
      exact ⟨b,rb.target_l Z order generic qu,(rb.member_l Z order generic qu pa).mp rp,
        (kLaw b w).mpr ⟨rb.target_l Z order generic qu,encode rb rw⟩⟩
    · rintro ⟨b,hb,ba,bw⟩
      obtain ⟨r,rb,rw⟩ := decode ((kLaw b w).mp bw).2
      exact (rw.member_l Z order generic qu' is' pz).mp ((rb.member_l Z order generic qu pa).mpr ba)
  have graph : Wc_graph_d C L K :=
    ⟨kFn.1.1,fun a x ax => ⟨(k.bound_l ax).1,
      fun b hb _ => (k.2.1 b hb).imp fun _ hy => hy.2,eqn a x ax⟩⟩
  obtain ⟨a,pa,ax⟩ := px
  have ay := (kLaw a y).mpr ⟨pa.target_l Z order generic qu,encode pa py⟩
  exact wc_value_unique_l ZE.1 (ZF.separates_l ZE) (is.well_founded_l (ZF.modelsKP ZE)) ⟨f,is.graph_l,ax⟩ ⟨K,graph,ay⟩

end YesMetaZFC.SetTheory.Stationary
