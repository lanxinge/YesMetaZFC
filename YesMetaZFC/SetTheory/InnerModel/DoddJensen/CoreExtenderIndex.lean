import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderTransfer

/-! # 闭支撑上的临界点像

恒等函数代表每个支撑坐标。常值 κ 的任意成员都有这种表示，
因而支撑 α 到支撑 β 的过渡恰将 α 送到 β，并逐点固定 α。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ θ δ X Y j A G T F α β γ f g ξ η x y z : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

structure Dj_closed_support_d (p : M.Models KP) (ω κ X θ Y j δ : M.Domain) : Prop
    extends Dj_long_d p ω κ X θ Y j δ where
  ordinal : M.IsOrdinal δ
  closedAt : Dj_closed_d θ j δ

namespace Dj_closed_support_d
variable (s : Dj_closed_support_d k ω κ X θ Y j δ)
include s

theoremₛ coordinates_l (cf : Dj_core_d k ω f) (fn : Fn0_d κ κ f)
    (id : ∀ i v, Rd_entry_d i v f → i = v)
    (xd : M.mem ξ δ) : Dj_eval_d k ω κ j δ f ξ ξ := by
  have ck := s.index_l C
  obtain_dep ⟨A,T,m,⟨ca,ta,ka,G,F,sp,raw,_⟩,_⟩ := (s.diagram_l C hw s.wf).cover ck
  have fg := (sp f).mpr ⟨fn.mono_target_l (ta κ ka),cf⟩
  obtainₛ Q, sq := ⟪κ ×ₖ κ⟫
  have r := s.real_l C hw ca ta ka sp raw
  have coords := r.coordinates_l Z (s.stock_l C hw sp) sq (ck.product_l Z hw ck sq)
    (fun R rq cr => s.agree_l C sq R cr (.inr rq)) s.closedAt fg id s.limit.1 s.ordinal
  exact ⟨A,G,T,F,⟨ca,ta,ka,sp,raw⟩,fg,xd,coords ξ xd⟩

theoremₛ move_l : Dj_jump_d (Dj_long_piece_d k ω κ j δ) κ δ := by
  have ck := s.index_l C
  obtain_dep ⟨A,T,m,p,ka⟩ := (s.diagram_l C hw s.wf).cover ck
  have data := p
  obtain_dep ⟨ca,ta,_,G,F,sp,raw,main⟩ := data
  obtainₛ Q, sq := ⟪κ ×ₖ κ⟫
  have cq := ck.product_l Z hw ck sq
  have full R (rq : M.MemberSubset R Q) cr := s.agree_l C sq R cr (.inr rq)
  have r := s.real_l C hw ca ta ka sp raw
  have stock := s.stock_l C hw sp
  obtain_dep ⟨H,hg,id⟩ := stock.identity_l Z (ta κ ka)
  have coords := r.coordinates_l Z stock sq cq full s.closedAt hg id s.limit.1 s.ordinal
  obtain_dep ⟨v,vt,kv⟩ := main.1.2.1 κ ka
  obtain_dep ⟨_,g,gg,con,η,yd,gv⟩ := (main.2 κ v).mp kv
  let y : Dj_term_m G δ := ⟨g,η,gg,yd⟩
  have eq : v = δ := by
    apply Z.1.eq_of_same_members
    intro u
    constructor
    · intro uv
      obtain_dep ⟨x,xu⟩ := r.onto_l Z (r.trans_l Z v vt u uv)
      obtain_dep ⟨i,iδ,ih⟩ := r.ordinal_rep_l Z stock sq cq full s.closedAt hg id xu (y := y) gv uv (by
        intro _ a l b _ lb ab
        exact (fn0_function_l k (r.functions _ gg)).1.2 l b κ lb (con l ((r.functions _ gg).bound_l lb).1) ▸ ab)
      let w : Dj_term_m G δ := ⟨H,i,hg,iδ⟩
      have same := (r.eq_l Z (x := w) (y := w) (coords i iδ) ih).mpr (r.refl_l Z w)
      exact same ▸ iδ
    · intro ud
      let w : Dj_term_m G δ := ⟨H,u,hg,ud⟩
      apply (r.member_l Z (x := w) (y := y) (coords u ud) gv).mpr
      obtain_dep ⟨ζ,a,b,zd,za,zb⟩ := r.joint ud yd
      apply (r.test_l Z (s.part _ zd) za zb (r.member _ _ hg gg)).mpr
      refine (r.principal_l Z (s.part _ zd)).mono_l fun _ _ i l hi hl => ?_
      have ik := (za.1.bound_l hi).2
      obtain_dep ⟨v,_,iv⟩ := (r.functions _ hg).2.1 i ik
      exact ⟨v,κ,iv,con l (zb.1.bound_l hl).2,id i v iv ▸ ik⟩
  exact ⟨A,T,m,p,eq ▸ kv⟩

variable (t : Dj_closed_support_d k ω κ X θ Y j β) (sub : M.MemberSubset δ β)
include t sub

theoremₛ critical_l : Dj_link_d k ω κ j δ β δ β ∧
    ∀ i, M.mem i δ → Dj_link_d k ω κ j δ β i i := by
  have ck := s.index_l C
  obtain_dep ⟨G,pool,_⟩ := dj_core_stock_l C hw ck ck
  obtain_dep ⟨h,hg,id⟩ := pool.identity_l Z (fun _ q => q)
  obtain ⟨fn,ch⟩ := (pool.read h).mp hg
  exact ⟨t.link_jump_l C hw sub (s.move_l C hw) (t.move_l C hw),
    fun i hi => ⟨h,i,s.coordinates_l C hw ch fn id hi,t.coordinates_l C hw ch fn id (sub i hi)⟩⟩

end Dj_closed_support_d

end YesMetaZFC.SetTheory.InnerModel
