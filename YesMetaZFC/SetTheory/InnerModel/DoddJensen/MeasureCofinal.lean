import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLevel
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalImage

/-! # 正规测度阶段沿共尾有界初等图上推

对每一对目标参数，先取一个共同的传递像界。原层内的两步闭包、纤维族
及尾段族分别给出见证池。相应的测度迹均随图搬运，不要求整份测度属于原层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}} {D X U e Y V j ω : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (st : Dj_stage_d D X U) (f : Ra_delta_map_d k X Y j)
  (map : Ra_fin_map_d k X U Y V j) (de : Rd_entry_d D e j)
  (co : Ra_cofinal_d Y j)
include st f map

omit f in
theoremₛ Ra_fin_map_d.trace_image_l {C W} (cw : Rd_entry_d C W j) :
    ∃ P Q, Ra_cut_d U C P ∧ Rd_entry_d P Q j ∧ Ra_cut_d V W Q := by
  obtain_dep ⟨a,oa,lev⟩ := st.level
  obtain_dep ⟨P,cut⟩ := ra_cut_exists_l k U C
  have px := (ja_value_closed_l K oa lev).2 C (map.inject.1.input_mem_of_pairMember cw) P cut
  obtain_dep ⟨Q,_,pq⟩ := map.inject.1.2.2 P px
  exact ⟨P,Q,cut,pq,map.cut cw pq cut⟩

include de co

/-- 一份传递界同时搬运交、补、向上封闭和正规性。 -/
private theoremₛ Dj_stage_d.local_image_l {x y} (hx : M.mem x Y) (hy : M.mem y Y) :
    ∃ W P Q R, M.TransitiveSet W ∧ M.mem x W ∧ M.mem y W ∧ Ra_cut_d V W P ∧
      M.MemberSubset Q V ∧ M.MemberSubset R V ∧ Dj_local_ultra_d e W P Q ∧ Dj_local_normal_d e W P R := by
  have ey := f.inject.1.output_mem_of_pairMember de
  obtain_dep ⟨a,oa,lx⟩ := st.level
  have cl := (ja_value_closed_l K oa lx).1
  have tx := ja_value_trans_l K lx
  obtain_dep ⟨B,W,bw,tb,tw,inW⟩ := map.cover_l Z st.level co [e,x,y] (by
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl <;> assumption) ⟨e,ey⟩
  have bx := f.inject.1.input_mem_of_pairMember bw
  have db := (map.member de bw).mpr (inW e (by simp))
  obtain_dep ⟨P,P',cut,pp,cut'⟩ := map.trace_image_l Z st bw
  obtain_dep ⟨E,step⟩ := rd_step_exists_l k B
  obtain_dep ⟨L,last⟩ := rd_step_exists_l k E
  have ex := rd_step_closed_l k cl bx tb step
  have ll := rd_step_closed_l k cl ex (rd_step_transitive_l Z.1 tb step) last
  obtain_dep ⟨L',_,move⟩ := f.inject.1.2.2 L ll
  obtain_dep ⟨Q,Q',cq,qq,cq'⟩ := map.trace_image_l Z st move
  obtain_dep ⟨H,hh,fib⟩ := rt_fibers_l k cl bx tb
  obtain_dep ⟨H',_,shift⟩ := f.inject.1.2.2 H hh
  obtain_dep ⟨R,R',cr,rr,cr'⟩ := map.trace_image_l Z st shift
  have ultra := dj_local_ultra_l Z tx bx ll st.ultra step last cut cq
  have norm := dj_local_normal_l k tx tb bx db hh st.ultra st.normal fib cut cr
  refine ⟨W,P',Q',R',tw,inW x (by simp),inW y (by simp),cut',
    fun _ h => (cq'.1 _ h).2,fun _ h => (cr'.1 _ h).2,?_,?_⟩
  · transferₛ from ultra via f.delta using [de,bw,pp,qq,dj_local_ultra_delta_l]
  · transferₛ from norm via f.delta using [de,bw,pp,rr,dj_local_normal_delta_l]

omit co in
private theoremₛ Dj_stage_d.tail_image_l :
    ∀ x, M.mem x e → ∃ A, M.mem A V ∧ ∀ i, M.mem i A → M.mem x i := by
  obtain_dep ⟨a,oa,lx⟩ := st.level
  obtain_dep ⟨B,bx,tb,db⟩ := ja_transitive_enclosure_l Z lx st.index
  obtain_dep ⟨L,ll,pool⟩ := dj_tail_pool_l k (ja_value_closed_l K oa lx).1 bx tb db
  obtain_dep ⟨L',_,move⟩ := f.inject.1.2.2 L ll
  obtain_dep ⟨P,Q,cut,pq,cut'⟩ := map.trace_image_l Z st move
  have src := dj_local_tails_l (ja_value_trans_l K lx) ll st.ultra cut st.tails pool
  have dst : Dj_local_tails_d e Q := by
    have delta {n} (a b : Term n) : (dj_local_tails_m a b).IsDelta0 :=
      .forallMem _ (.existsMem _ (.forallMem _ (.mem ..)))
    transferₛ from src via f.delta using [de,pq,delta]
  intro x xe
  obtain_dep ⟨A,aq,tail⟩ := dst x xe
  exact ⟨A,(cut'.1 A aq).2,tail⟩

theoremₛ Dj_stage_d.cofinal_l (vy : M.MemberSubset V Y) (ly : Ra_level_d V Y) : Dj_stage_d e Y V := by
  have oe : M.IsOrdinal e := by transferₛ from st.ordinal via f.delta using [de] reading KP.ord0_sat_l
  have pair {x y} (hx : M.mem x Y) (hy : M.mem y Y) := st.local_image_l Z f map de co hx hy
  have one x (xv : M.mem x V) : M.MemberSubset x e ∧ ∃ y, M.mem y x := by
    obtain_dep ⟨_,_,_,_,_,xw,_,cut,_,_,spec,_⟩ := pair (vy _ xv) (vy _ xv)
    have ⟨sub,ne⟩ := spec.1 x (cut.2 x xw xv)
    exact ⟨sub,ne.imp fun _ h => h.1⟩
  have top : M.mem e V := by
    obtain_dep ⟨_,_,lx⟩ := st.level
    obtain_dep ⟨C,cx,_,dc⟩ := ja_transitive_enclosure_l Z lx st.index
    obtain_dep ⟨W,_,cw⟩ := f.inject.1.2.2 C cx
    obtain_dep ⟨P,Q,cut,pq,cut'⟩ := map.trace_image_l Z st cw
    exact (cut'.1 e ((map.member de pq).mp (cut.2 D dc st.ultra.base.top))).2
  refine ⟨ly,oe,f.inject.1.output_mem_of_pairMember de,
    ⟨⟨fun x xv => (one x xv).1,top,?_⟩,fun x xv => (one x xv).2,?_,?_⟩,?_,st.tail_image_l Z f map de⟩
  · intro x y xv yv
    obtain_dep ⟨_,_,_,_,_,xw,yw,cut,sub,_,u,_⟩ := pair (vy _ xv) (vy _ yv)
    obtain_dep ⟨z,zq,zx,zy⟩ := u.2.1 x (cut.2 x xw xv) y (cut.2 y yw yv)
    exact ⟨z,sub _ zq,zx,zy⟩
  · intro x y xv yy ye xy
    obtain_dep ⟨_,_,_,_,_,xw,yw,cut,_,_,u,_⟩ := pair (vy _ xv) yy
    exact (cut.1 y (u.2.2.1 x (cut.2 x xw xv) y yw ye xy)).2
  · intro x y xx xe yy diff
    obtain_dep ⟨_,_,_,_,_,xw,yw,cut,_,_,u,_⟩ := pair xx yy
    exact (u.2.2.2 x xw y yw xe (fun t ht => ((diff t).mp ht).1)
      (fun t ht => (diff t).trans (and_iff_right ht))).imp
      (fun h => (cut.1 x h).2) (fun h => (cut.1 y h).2)
  · intro A g av gy fn reg
    obtain_dep ⟨W,_,_,_,tw,aw,gw,cut,_,sub,_,rule⟩ := pair (vy _ av) gy
    have localFn := fn.retarget_l (C := W) fun _ _ h => (rd_entry_transitive_l tw gw h).2
    obtain_dep ⟨y,ye,E,er,all⟩ := rule A (cut.2 A aw av) g gw localFn fun i hi v _ iv => reg i v hi iv
    exact ⟨y,E,ye,sub _ er,all⟩

end YesMetaZFC.SetTheory.InnerModel
