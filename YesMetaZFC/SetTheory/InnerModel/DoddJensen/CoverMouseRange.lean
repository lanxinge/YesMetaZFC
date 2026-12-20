import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateRange
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseShift
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerMouse

/-! # 迭代目标上的低参数覆盖

目标层不必属于 K。先用 τ+1 和指定对象的有限序数名字取生成鼠，再在该鼠中覆以小壳。
逆坍塌在 τ 以下恒等，故最后读出的仍是原来的序数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A r p d X U e Y V f : M.Domain}
  {Φ : List Lr_formula} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 在真实可迭代层中纳入一个任意对象及 j[r]。所得闭集在 τ 以下由 K 中小集覆盖。 -/
theoremₛ Dj_lift_d.mouse_range_l {q} (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
    (g : Dj_lift_d k ω μ δ κ τ η B j A Φ) (re : M.mem r η)
    (it : Dj_iterable_d k e Y V) (sub : M.MemberSubset V Y) (te : M.mem τ e) (qy : M.mem q Y) :
    ∃ H F γ O, Dj_core_d k ω H ∧ M.CardinalLessOrEqual I H μ ∧
      M.IsOrdinal γ ∧ Ra_order_value_d V γ Y O ∧ Ra_sw_closed_d k ω V Y O F ∧ M.mem q F ∧
      (∀ x, M.mem x r → ∃ y, M.mem y F ∧ Rd_entry_d x y j) ∧
      ∀ y, M.mem y τ → M.mem y F → M.mem y H := by
  obtain_dep ⟨b,ob,ly⟩ := (it.stage_l Z).level
  obtain_dep ⟨d',T,W,u,_,D,_,_,_,m,_,_,dst,src,back,⟨q',qq⟩,fix⟩ := it.name_core_l Z hw te qy
  have same : D = V := ra_cut_unique_l Z.1 dst.1
    ⟨fun x xv => ⟨sub x xv,xv⟩,fun _ _ h => h⟩
  subst D
  obtain_dep ⟨s,code⟩ := pc_triple_exists_l k d' T W
  have mouse : Dj_mouse_code_d k ω s := ⟨d',T,W,code,m⟩
  have sT := m.2.1.stage_l Z
  have data := Dj_mouse_construct_d.coordinates_l Z code
  have ct := dj_core_of_single_l Z (.inr ⟨s,mouse,data.2.1⟩)
  have cw := dj_core_of_single_l Z (.inr ⟨s,mouse,data.2.2⟩)
  have low x (xt : M.mem x τ) := fix x (.inl xt)
  obtain_dep ⟨E,ce,⟨_,size⟩,cover⟩ := g.small r re
  obtainₛ D,cut := ⟪x ∈ E | x ∈ T⟫
  have sub x dx := ((cut x).mp dx).1
  obtainₛ _,inc := ⟪D ↪ E⟫ using I via sub
  have small : Dj_envelope_d k ω μ T D := ⟨ct.cut_l Z hw ce (ra_cut_iff_l.mpr cut),
    ZF.exists_compositionInjection Z I inc size,fun x dx => ((cut x).mp dx).2⟩
  obtain_dep ⟨S,ss,add,put⟩ := small.insert_l Z hw inf ct (back.inject.1.input_mem_of_pairMember qq)
  obtain_dep ⟨a',oa',lt⟩ := sT.level
  obtain_dep ⟨β,Q,oβ,order⟩ := ja_order_rep_l Z oa' lt
  obtain_dep ⟨H,bound,hull⟩ := ss.hull_l C hw inf cw ct oβ order
  -- 小壳沿逆坍塌送入目标。
  obtain_dep ⟨γ,O,oγ,ordY⟩ := ja_order_rep_l Z ob ly
  obtainₛ F,img := ⟪y ∈ Y | ∃ x ∈ H, rd_entry0_sat_l(x,y,u)⟫
  have im y : M.mem y F ↔ ∃ x, M.mem x H ∧ Rd_entry_d x y u :=
    (img y).trans ⟨And.right,fun t => t.elim fun _ h => ⟨back.inject.1.output_mem_of_pairMember h.2,_,h⟩⟩
  have closed := hull.2.1.image_l Z hw oa' lt ob ly oβ order oγ ordY src.2 dst.2 back im
  refine ⟨H,F,γ,O,bound.core,bound.size,oγ,ordY,closed,(im q).mpr ⟨q',hull.1 _ put,qq⟩,?_,?_⟩
  · intro x xr
    have xe := g.height.transitive r re x xr
    obtain_dep ⟨y,xy⟩ := g.toLr_map_d.value_l (g.trans η (g.toLr_map_d.src_l g.image) x xe)
    have yy := low y ((g.toLr_map_d.mem_l Z hw xy g.image).mp xe)
    have yd := (cut y).mpr ⟨cover x xr y xy,back.inject.1.input_mem_of_pairMember yy⟩
    exact ⟨y,(im y).mpr ⟨y,hull.1 _ (add _ yd),yy⟩,xy⟩
  · intro y yt yf
    obtain_dep ⟨x,xh,xy⟩ := (im y).mp yf
    exact back.inject.2 x y y xy (low y yt) ▸ xh

/-- 任何这样的 Σ₁ 提升都会给出 j[η] 的单份覆盖。 -/
theoremₛ Dj_lift_d.mouse_cover_l (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
    (g : Dj_lift_d k ω μ δ κ τ η B j A Φ) (st : Dj_stage_d d X U)
    (gen : Dj_gen1_d k ω d X U r p) (re : M.mem r η)
    (it : Dj_iterable_d k e Y V) (te : M.mem τ e) (emb : Spred_s1_emb_d I X U Y V f)
    (agree : ∀ ⦃i y⦄, M.mem i η → Rd_entry_d i y j → Rd_entry_d i y f) :
    Dj_hit_d k ω μ j η := by
  obtain_dep ⟨a,oa,lx⟩ := st.level
  obtain_dep ⟨b,ob,ly⟩ := (it.stage_l Z).level
  obtain_dep ⟨c,R,l,P,sx,sy,map⟩ := emb
  obtain_dep ⟨q,qy,pq⟩ := map.inject.1.2.2 p gen.parameter_mem_l
  obtain_dep ⟨H,F,γ,O,core,size,oγ,ordY,closed,qf,cover,low⟩ := g.mouse_range_l C hw inf re it sy.2.1 te qy
  obtainₛ G,sep := ⟪x ∈ X | ∃ y ∈ F, rd_entry0_sat_l(x,y,f)⟫
  have pre x : M.mem x G ↔ ∃ y, M.mem y F ∧ Rd_entry_d x y f :=
    (sep x).trans ⟨And.right,fun t => t.elim fun _ h => ⟨map.inject.1.input_mem_of_pairMember h.2,_,h⟩⟩
  obtain_dep ⟨_,_,_,J,α,L,M₀,trace,oα,orderX,seed,all⟩ := gen
  have same : J = U := ra_cut_unique_l Z.1 trace
    ⟨fun x xu => ⟨sx.2.1 x xu,xu⟩,fun _ _ h => h⟩
  subst J
  have pull := closed.preimage_l Z hw oa lx ob ly oα orderX oγ ordY sx sy map pre
  have target {x y} (xe : M.mem x η) (xy : Rd_entry_d x y j) :=
    (g.toLr_map_d.mem_l Z hw xy g.image).mp xe
  have seedG : M.MemberSubset M₀ G := by
    intro x hx
    apply (pre x).mpr
    rcases (seed x).mp hx with xr | rfl
    · have xe := g.height.transitive r re x xr
      obtain_dep ⟨y,yf,xy⟩ := cover x xr
      exact ⟨y,yf,agree xe xy⟩
    · exact ⟨q,qf,pq⟩
  refine ⟨H,core,size,?_⟩
  intro i ie y iy
  have edge := agree ie iy
  obtain_dep ⟨v,vf,iv⟩ := (pre i).mp (all.2.2 _ seedG pull i (map.inject.1.input_mem_of_pairMember edge))
  have yf : M.mem y F := map.inject.1.1.2 i v y iv edge ▸ vf
  exact low y (target ie iy) yf

end YesMetaZFC.SetTheory.InnerModel
