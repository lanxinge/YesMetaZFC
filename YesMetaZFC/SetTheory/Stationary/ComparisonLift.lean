import YesMetaZFC.SetTheory.Stationary.ComparisonEvaluation
import YesMetaZFC.Model.Forcing.Ground.LocalExtension
open scoped YesMetaZFC.Tactic.Slim

/-! # 由原壳向较高秩层提升逐位见证 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {E : Structure.{v}} (ZE : E.Models ZF) (e : M.Domain → E.Domain)
    (ei : Function.Injective e) (ef : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable {c X R : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
local_alias "H₀" => smdl_structure_l I (R := R) src.1.2.1
variable {d Y S : E.Domain} (dst : Smem_d J d Y S) (yt : E.TransitiveSet Y)
local_alias "H₁" => smdl_structure_l J (R := S) dst.1.2.1

include Z ei ef in
/-- 旧的每个条件子集都在壳里，故壳泛型也满足较高层给出的稠密要求。 -/
theoremₛ mq_filter_l {Q T W H} (all : ∀ B, M.MemberSubset B Q → M.mem B X)
    (coded : Gset_d (e Q) (e T) (e Q) (e X) H) :
    Gset_d (e Q) (e T) (e Q) (e W) H := by
  refine ⟨coded.proper,coded.inhabited,coded.upward,coded.directed,?_⟩
  intro p hp D hd dense
  obtain ⟨D,_,rfl⟩ := (ef W D).mp hd
  obtainₛ A, cut := ⟪x ∈ Q | x ∈ D⟫
  have ax := all _ (fun x hx => ((cut x).mp hx).1)
  have law x : E.mem x (e A) ↔ E.mem x (e Q) ∧ E.mem x (e D) := by
    constructor
    · intro ha
      obtain ⟨a,aa,rfl⟩ := (ef A x).mp ha
      exact ⟨(image_member_l e ei ef).mpr ((cut a).mp aa).1,(image_member_l e ei ef).mpr ((cut a).mp aa).2⟩
    · rintro ⟨xq,xd⟩
      obtain ⟨a,aq,rfl⟩ := (ef Q x).mp xq
      exact (image_member_l e ei ef).mpr ((cut a).mpr ⟨aq,(image_member_l e ei ef).mp xd⟩)
  obtain ⟨r,hr,ra⟩ := coded.meets _ hp _ ((image_member_l e ei ef).mpr ax) (by
    intro q hq
    obtain ⟨r,rq,rd⟩ := dense q hq
    exact ⟨r,rq,(law r).mpr ⟨rq.1,rd⟩⟩)
  exact ⟨r,hr,((law r).mp ra).2⟩

include ei ef tr yt in
/-- 实数名可以移动。各位所用的数字和判值条件都在逐点固定的低层中。 -/
theoremₛ mq_lift_l (zh : Extensional (H₀)) (zk : Extensional (H₁))
    (g : (H₀).Domain → (H₁).Domain) (elem : Pe_d g)
    (Q T w a : (H₀).Domain)
    (ew : (g w).val = e w.val)
    (fixed : ∀ x, M.mem x.val Q.val ∨ M.mem x.val w.val → (g x).val = e x.val)
    {H x s} (coded : Gset_d (e Q.val) (e T.val) (e Q.val) (e X) H)
    (claim : Mq_claim_d s (e X) (e Q.val) (e T.val) (e w.val) (e a.val) H x) :
    Mq_claim_d s Y (g Q).val (g T).val (g w).val (g a).val H x := by
  have inH v (hv : E.mem v H) : ∃ p : (H₀).Domain,
      e p.val = v ∧ (g p).val = v := by
    obtain ⟨p,pq,rfl⟩ := (ef _ _).mp (coded.proper v hv).1
    exact ⟨⟨p,tr _ Q.property p pq⟩,rfl,fixed _ (.inl pq)⟩
  have digit v (hv : E.mem v (g w).val) : ∃ p : (H₀).Domain,
      e p.val = v ∧ (g p).val = v := by
    rw [ew] at hv
    obtain ⟨p,pw,rfl⟩ := (ef _ _).mp hv
    exact ⟨⟨p,tr _ w.property p pw⟩,rfl,fixed _ (.inr pw)⟩
  obtain ⟨τ,ht,b,hb,p,hp,r,hr,base,test,rows⟩ := claim
  obtain ⟨t,tx,rfl⟩ := (ef _ _).mp ht
  let u : (H₀).Domain := ⟨t,tx⟩
  obtain ⟨b₀,rfl,gb⟩ := inH b hb
  obtain ⟨p₀,rfl,gp⟩ := inH p hp
  obtain ⟨r₀,rfl,gr⟩ := inH r hr
  refine ⟨(g u).val,(g u).property,_,hb,_,hp,_,hr,?_,?_,?_⟩
  · rw [← gb,← gp]
    apply (nr_base_read_l J dst yt zk (g Q) (g T) (g w) (g b₀) (g u) (g p₀)).mpr
    have h : Nr_base_d X Q.val T.val w.val b₀.val t p₀.val := by
      transferₛ from base via e using [nr_base_delta_l] reading nr_base_sat_l
    obtain ⟨v,cv,fn⟩ := (nr_base_read_l I src tr zh Q T w b₀ u p₀).mp h
    refine ⟨g v,(em_check_l zh zk g elem).mp cv,?_⟩
    transferₛ from fn via elem using [zh,zk] reading fn_name_sat_l
  · rw [← gb,← gr]
    apply (qs_check_read_l J dst yt zk (mq_root_closed_l s) (g Q) (g T) (g u) (g w) (g a)
      (g b₀) (g u) (g r₀)).mpr
    have h : Qs_check_d (mq_root_m s) X Q.val T.val t w.val a.val b₀.val t r₀.val := by
      transferₛ from test via e using [qs_check_delta_l,mq_root_closed_l s] reading qs_check_sat_l
    have force := (qs_check_read_l I src tr zh (mq_root_closed_l s) Q T u w a b₀ u r₀).mp h
    transferₛ from force via elem using [zh,zk,mq_root_closed_l s] reading qs_force_sat_l
  · intro i hi v hv iv
    obtain ⟨r,hr,edge⟩ := rows i (ew ▸ hi) v (ew ▸ hv) iv
    obtain ⟨i₀,rfl,gi⟩ := digit i hi
    obtain ⟨v₀,rfl,gv⟩ := digit v hv
    obtain ⟨d₀,rfl,gd⟩ := inH r hr
    refine ⟨_,hr,?_⟩
    rw [← gb,← gi,← gv,← gd]
    apply (nr_edge_read_l J dst yt zk (g Q) (g T) (g b₀) (g u) (g i₀) (g v₀) (g d₀)).mpr
    have h : Nr_edge_d X Q.val T.val b₀.val t i₀.val v₀.val d₀.val := by
      transferₛ from edge via e using [nr_edge_delta_l] reading nr_edge_sat_l
    have known := (nr_edge_read_l I src tr zh Q T b₀ u i₀ v₀ d₀).mp h
    transferₛ from known via elem using [zh,zk] reading nentry_sat_l

end YesMetaZFC.SetTheory.Stationary
