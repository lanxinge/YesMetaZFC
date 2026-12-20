import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActivePreservation
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveGeneration
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredSkolem

/-! # 活动提升的低参数覆盖

将目标前驱、端点与参数像打包为一个对象。目标宏后继上的普通 Skolem 壳
包含全部无参数程序图。其逆像在源端生成 η，从而原来在 K 中取得的
同一个小壳已经覆盖 j[η]。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A θ L T V W Y P U Y' P' S G s p : M.Domain}
  {Φ : List Lr_formula} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {h : Dj_active_lift_m k ω η B j θ V W Y P} (r : Dj_regular_lift_d L h)
  (u : Ra_measured_m k ω θ U h.target.U Y' P') (eq : u.V = h.predicate)
  (st : Dj_stage_d θ T V) (sub : M.MemberSubset Y T) (cut : Ra_cut_d L T V)
  (it : Dj_iterable_d k θ Y' U) (cut' : Ra_cut_d L Y' U)
include r u eq st sub cut cut'

private theoremₛ Dj_regular_lift_d.closed_preimage_l (st' : Dj_stage_d θ Y' U)
    (cl : Rd_closed_d S)
    (app : ∀ ⦃n F a b⦄, Rd_entry_d n F P' → M.mem a S → Rd_entry_d a b F → M.mem b S)
    (pre : ∀ x, M.mem x G ↔ ∃ y, M.mem y S ∧ Rd_entry_d x y h.target.g) :
    Ra_mclosed_d W P h.n G := by
  have map := h.target.map
  have sw : M.MemberSubset G W := by
    intro x xg
    obtain_dep ⟨_,_,xy⟩ := (pre _).mp xg
    exact map.inject.1.input_mem_of_pairMember xy
  refine ⟨sw,?_,?_⟩
  · intro o a b c ag bg cg x val
    obtain_dep ⟨d,ds,ad⟩ := (pre _).mp ag
    obtain_dep ⟨e,es,be⟩ := (pre _).mp bg
    obtain_dep ⟨f,fs,cf⟩ := (pre _).mp cg
    have xw := (h.target.base_l Z).closed o _ _ _ (sw _ ag) (sw _ bg) (sw _ cg) x val
    obtain_dep ⟨y,_,xy⟩ := map.inject.1.2.2 x xw
    have m := (h.map_l Z eq u.model).s0_l I
    have result := (m.rud_l I k h.model u.model (h.target.base_l Z).trans (u.base_l Z).trans
      o ad be cf xy).mp val
    exact (pre _).mpr ⟨y,cl o _ _ _ ds es fs _ result,xy⟩
  · intro F nf x xg z xz
    obtain_dep ⟨y,ys,xy⟩ := (pre _).mp xg
    obtain_dep ⟨H,nh,comm,_⟩ := r.preserve_l C u eq (fun x xv => (cut.1 x xv).2)
      (fun x xu => (cut'.1 x xu).2) st sub st' nf (.inr rfl)
    obtain_dep ⟨v,_,yv⟩ := (u.bound_l Z nh).2.1 y (map.inject.1.output_mem_of_pairMember xy)
    exact (pre z).mpr ⟨v,app nh ys yv,comm x y z v xy xz yv⟩

include it

theoremₛ Dj_regular_lift_d.cover_l (inf : M.IsInfiniteCardinal I ω μ)
    (g : Dj_lift_d k ω μ δ κ τ η B j A Φ) (tt : M.mem τ θ) (se : M.mem s η)
    (gen : Ra_mgenerates_d W P h.n s p η) : Dj_hit_d k ω μ j η := by
  have map := h.target.map
  have st' := it.stage_l Z
  have uy : M.MemberSubset U Y' := fun x xu => (cut'.1 x xu).1
  obtain_dep ⟨c,R,sy⟩ := spred_exists_l I Z ⟨θ,st'.index⟩ uy
  obtain_dep ⟨q,qu,pq⟩ := map.inject.1.2.2 p gen.parameter
  have cl := (ja_step_spec_l K u.step).1.1
  obtain_dep ⟨v,vy,tq⟩ := cl.pair_l k u.endpoint ((ja_step_spec_l K u.step).2.1 _ qu)
  obtain_dep ⟨w,wy,tag⟩ := cl.pair_l k (u.inside_l Z) vy
  obtain_dep ⟨H,S,_,_,hc,size,og,ord,sw,ws,low,keep⟩ :=
    g.mouse_range_l C h.omega inf se it uy tt wy
  obtain ⟨qs,rud,app⟩ := sw.measured_l Z u sy og ord ws ⟨v,tq,tag⟩
  let f := h.target.g
  obtainₛ G,read := ⟪x ∈ W | ∃ y ∈ S, rd_entry0_sat_l(x,y,f)⟫
  have pre x : M.mem x G ↔ ∃ y, M.mem y S ∧ Rd_entry_d x y f :=
    (read x).trans ⟨And.right,fun t => ⟨map.inject.1.input_mem_of_pairMember t.choose_spec.2,t⟩⟩
  have closed := r.closed_preimage_l C u eq st sub cut cut' st' rud app pre
  have sg : M.MemberSubset s G := by
    intro x xs
    obtain_dep ⟨y,ys,xy⟩ := low x xs
    exact (pre x).mpr ⟨y,ys,h.target.extend (g.height.transitive s se x xs) xy⟩
  have all := gen.generate G sg ((pre p).mpr ⟨q,qs,pq⟩) closed
  refine ⟨H,hc,size,?_⟩
  intro x xe y xy
  obtain_dep ⟨v,vs,xv⟩ := (pre x).mp (all x xe)
  have yt := (g.toLr_map_d.mem_l Z h.omega xy g.image).mp xe
  exact keep y yt (map.inject.1.1.2 _ _ _ xv (h.target.extend xe xy) ▸ vs)

end YesMetaZFC.SetTheory.InnerModel
