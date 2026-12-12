import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLimitCopyRaw
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLimitCode

/-! # 单测度迭代的极限复制嵌入

沿目标极限回拉商的良基性，再坍塌源极限。任意有限组参数可放进同一阶段，
在该阶段比较有界真值，然后用两个规范投影回到极限。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

set_predicate Dj_lim_copy_entry_d / dj_lim_copy_entry_m (P₀ J P x y) in M :=
  ⟪∃ i f p q a b, rd_entry_sat_l(i,f,J) ∧ rd_entry_sat_l(i,p,P₀) ∧ rd_entry_sat_l(i,q,P) ∧
    rd_entry_sat_l(a,b,f) ∧ rd_entry_sat_l(a,x,p) ∧ rd_entry_sat_l(b,y,q)⟫

variable (e : Extensional M) in
set_predicate Dj_lim_copy_map_d / dj_lim_copy_map_m (P₀ J P f) in M using e :=
  ⟪(∀ z ∈ f, ∃ x y, kpair_sat_l(z,x,y)) ∧
    (∀ x y, rd_entry0_sat_l(x,y,f) ↔ Dj_lim_copy_entry_d(P₀,J,P,x,y))⟫

/-- 同一阶段列与两列规范投影唯一确定极限复制。 -/
theorem Dj_lim_copy_map_d.unique_l (k : M.Models KP) {P₀ J P f g : M.Domain}
    (s : Dj_lim_copy_map_d P₀ J P f) (t : Dj_lim_copy_map_d P₀ J P g) : f = g :=
  (show M.IsSetRelation (kp_pair_l k) f from s.1).eq_of_pairMember_iff k.1 t.1
    (fun x y => (s.2 x y).trans (t.2 x y).symm)

/-- 真实目标极限给出源极限和有界初等复制，复制图由任一阶段的投影读取。 -/
theorem dj_limit_copy_l (Z : M.Models ZF) {α L Q₀ G₀ K₀ Q G K J b Y V P : M.Domain}
    (s : Dj_lim_diagram_d (kp_pair_l (ZF.modelsKP Z)) α L Q₀ G₀ K₀)
    (t : Dj_lim_diagram_d (kp_pair_l (ZF.modelsKP Z)) α L Q G K)
    (copy : Dj_lim_copy_d (ZF.modelsKP Z) α Q₀ G₀ K₀ Q G K J)
    (next : Dj_limit_succ_d α L Q G K b Y V P) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ b₀ Y₀ V₀ P₀ d₀ W₀ d W f, Dj_limit_succ_d α L Q₀ G₀ K₀ b₀ Y₀ V₀ P₀ ∧ Dj_stage_d b₀ Y₀ V₀ ∧
      ∃ sx : Spred_d I d₀ Y₀ V₀ W₀, ∃ sy : Spred_d I d Y V W,
        Spred_s0map_d I d₀ W₀ d W f sx.1 sy.1 ∧ Rd_entry_d b₀ b f ∧ Dj_lim_copy_map_d P₀ J P f := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have old := next
  obtain_dep ⟨A',p',H',R',q',c',C',S',E',F',raw',iso',_,_,ne',_⟩ := next
  have ne : ∃ i, M.mem i α := ne'.imp fun _ h => h.1
  obtain_dep ⟨A,p,H,R,q,c,C,S,E,raw,lift⟩ := dj_jensen_limit_l Z t ne
  have wf : Wf_rel_d C E := by
    obtain ⟨_,_,_,_,rfl,_,rfl⟩ := raw.unique_l k raw'
    exact iso'.well_founded_l k
  obtain_dep ⟨A₀,p₀,H₀,R₀,q₀,c₀,C₀,S₀,E₀,raw₀,lift₀⟩ := dj_jensen_limit_l Z s ne
  obtain_dep ⟨g,ginj,gread,gmem⟩ := raw₀.copy_l Z s t copy raw
  have wf₀ := wf_of_map_l Z wf (fn0_of_function_l k ginj.1)
    (fun B D U V bd bu dv => (gmem B D U V bu dv).mp bd)
  obtain_dep ⟨Y₀,F₀,V₀,d₀,W₀,P₀,b₀,iso₀,mark₀,dst₀,cone₀,proj₀,stage₀,elem₀,crit₀⟩ := lift₀ wf₀
  obtain_dep ⟨Y₁,F₁,V₁,d,W,P₁,b₁,iso,mark,dst,cone,proj,_,elem,crit⟩ := lift wf
  have result₀ : Dj_limit_succ_d α L Q₀ G₀ K₀ b₀ Y₀ V₀ P₀ :=
    ⟨A₀,p₀,H₀,R₀,q₀,c₀,C₀,S₀,E₀,F₀,raw₀,iso₀,mark₀,proj₀,
      ne.imp (fun i hi => ⟨hi,(s.index_domain i).mp hi⟩),crit₀⟩
  have result : Dj_limit_succ_d α L Q G K b₁ Y₁ V₁ P₁ :=
    ⟨A,p,H,R,q,c,C,S,E,F₁,raw,iso,mark,proj,ne',crit⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := result.unique_l Z old
  obtain_dep ⟨f,inj,route⟩ := dj_collapse_copy_l Z iso₀ iso ginj
  have entry x y : Rd_entry_d x y f ↔ Dj_lim_copy_entry_d P₀ J P₁ x y := by
    constructor
    · intro xy
      obtain_dep ⟨B,D,bx,bd,dy⟩ := (route x y).mp xy
      obtain_dep ⟨i,a,b,h,u,v,ih,ab,ua,vb,ub,vd⟩ := (gread B D).mp bd
      have hi := (copy.domain i).mpr ⟨h,ih⟩
      obtain_dep ⟨p,ip⟩ := (cone₀.domain i).mp hi
      obtain_dep ⟨q,iq⟩ := (cone.domain i).mp hi
      exact ⟨i,h,p,q,a,b,ih,ip,iq,ab,((proj₀.2.2.2 i p ip).2 a x).mpr ⟨u,B,ua,ub,bx⟩,
        ((proj.2.2.2 i q iq).2 b y).mpr ⟨v,D,vb,vd,dy⟩⟩
    · rintro ⟨i,h,p,q,a,b,ih,ip,iq,ab,ax,by'⟩
      obtain_dep ⟨u,B,ua,ub,bx⟩ := ((proj₀.2.2.2 i p ip).2 a x).mp ax
      obtain_dep ⟨v,D,vb,vd,dy⟩ := ((proj.2.2.2 i q iq).2 b y).mp by'
      exact (route x y).mpr ⟨B,D,bx,(gread B D).mpr ⟨i,a,b,h,u,v,ih,ab,ua,vb,ub,vd⟩,dy⟩
  obtain_dep ⟨j,hj⟩ := ne
  obtain_dep ⟨a,ja⟩ := (s.index_domain j).mp hj
  obtain_dep ⟨b,jb⟩ := (t.index_domain j).mp hj
  obtain_dep ⟨h,jh⟩ := (copy.domain j).mp hj
  obtain_dep ⟨p,jp⟩ := (cone₀.domain j).mp hj
  obtain_dep ⟨q,jq⟩ := (cone.domain j).mp hj
  have critical := (entry b₀ b₁).mpr ⟨j,h,p,q,a,b,jh,jp,jq,copy.critical j h a b jh ja jb,
    crit₀ j a p ja jp,crit j b q jb jq⟩
  refine ⟨b₀,Y₀,V₀,P₀,d₀,W₀,d,W,f,result₀,stage₀,dst₀,dst,⟨inj,?_⟩,critical,inj.1.1.1,entry⟩
  intro n φ cφ dφ ρ η rep
  obtain_dep ⟨O,hQ₀⟩ := it_model_family_l k s.relation.model_function s.relation.model_domain
  obtain_dep ⟨i,c,X,R,_,ic,sm,x,hx⟩ := dj_lim_common_l k raw₀.1 raw₀.2.1 iso₀ hQ₀ hj s.relation.models
    (fun k => (ρ.bound k).val) (fun k => (ρ.bound k).property)
  have hi := (hQ₀.bound_l ic).1
  obtain_dep ⟨_,_,A,_,_,_,sx⟩ := s.source i c X R ic sm
  obtain_dep ⟨e,ie⟩ := (t.relation.model_domain i).mp hi
  obtain_dep ⟨T,S,smt⟩ := t.relation.models i e ie
  obtain_dep ⟨_,_,B,_,_,_,sy⟩ := t.source i e T S ie smt
  obtain_dep ⟨h,ih⟩ := (copy.domain i).mp hi
  obtain_dep ⟨p,ip⟩ := (cone₀.domain i).mp hi
  obtain_dep ⟨q,iq⟩ := (cone.domain i).mp hi
  let left : Dj_lim_node_m I Q₀ P₀ := ⟨i,c,X,A,R,p,ic,ip,sx⟩
  let right : Dj_lim_node_m I Q P₁ := ⟨i,e,T,B,S,q,ie,iq,sy⟩
  have move := copy.stages i h c X A R e T B S ih ic ie sx sy
  have out r := move.inject.1.2.2 (x r) (hx r).1
  let y r := Classical.choose (out r)
  have hy r := Classical.choose_spec (out r)
  obtain_dep ⟨a,ha⟩ := sm.2.1
  obtain_dep ⟨b,hb⟩ := smt.2.1
  let ξ : left.env_m n := ⟨fun r => ⟨x r,(hx r).1⟩,fun _ => ⟨a,ha⟩⟩
  let θ : right.env_m n := ⟨fun r => ⟨y r,(hy r).1⟩,fun _ => ⟨b,hb⟩⟩
  have xp r := ((proj₀.2.2.2 i p ip).2 (x r) (ρ.bound r).val).mpr (hx r).2
  have yq r : Rd_entry_d (y r) (η.bound r).val q := by
    obtain_dep ⟨z,_,yz⟩ := (cone.projection i q e T S iq ie smt).1.1.2.2 (y r) (hy r).1
    have eq := inj.1.1.2 (ρ.bound r).val z (η.bound r).val
      ((entry (ρ.bound r).val z).mpr ⟨i,h,p,q,x r,y r,ih,ip,iq,(hy r).2,xp r,yz⟩) (rep r)
    exact eq ▸ yz
  exact ((elem₀ left).source φ cφ (.bounded dφ) ξ ρ xp).symm.trans
    ((move.source φ cφ dφ ξ θ (fun r => (hy r).2)).trans ((elem right).source φ cφ (.bounded dφ) θ η yq))

end YesMetaZFC.SetTheory.InnerModel
