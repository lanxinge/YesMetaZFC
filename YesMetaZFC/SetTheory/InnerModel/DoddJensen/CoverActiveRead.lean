import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveFresh
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveReturn

/-! # 在下一个临界点精确读取测度

将新点送入决定集，保持旧壳、谓词层和两个程序图，再将有界判定反射回来。
这给出全部新点上的结论，因而也能用于长度只有 ω 的临界列。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Dj_marked_m
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω η B d X U θ T V W Y P n m i x y z w A F G : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
variable (h : Dj_marked_m k ω η B d X U θ T V W Y P n)
local_alias "Span" => Ra_mspan_d W P n h.s h.q h.r.N
variable (a : Span i A) (iz : Rd_entry_d i z h.r.N)
include h a iz

theoremₛ member_l (xa : M.mem x A) (sub : M.MemberSubset x θ) : M.mem x V ↔ M.mem z x := by
  have st := h.r.stage_l Z
  have xt := h.gap.inside _ ((ja_step_spec_l K h.t.step).2.1 _ (a.2.1.1 x xa))
  have read {D} (dv : M.mem D V) : ∃ u, M.mem u D ∧ (M.mem z x ↔ M.mem u x) := by
    obtain_dep ⟨u,g,ud,zu,r,fix,_⟩ := h.fresh_l Z a iz dv
    refine ⟨u,ud,?_⟩
    transferₛ via (r.delta_l Z) using [zu,fix x xa] reading Formula.satisfies_mem_iff
  refine ⟨fun xv => ?_,fun zx => ?_⟩
  · obtain_dep ⟨u,ux,eq⟩ := read xv
    exact eq.mpr ux
  obtain_dep ⟨_,ob,lt⟩ := st.level
  obtain_dep ⟨D,dt,diff⟩ := (ja_value_closed_l K ob lt).1.exists_l k .diff st.index xt st.index
  apply (st.ultra.decides x D xt sub dt diff).resolve_right
  intro dv
  obtain_dep ⟨u,ud,eq⟩ := read dv
  exact ((diff u).mp ud).2 (eq.mp zx)

theoremₛ observe_l {ret : Bool} (mf : Rd_entry_d m F P)
    (sample : Dj_sampled_d ret V W F G) (xa : M.mem x A) (ya : M.mem y A)
    (val : Ra_section_d W F x z w) (xy : Rd_entry_d x y G) : Dj_observe_d ret z x w y := by
  obtain_dep ⟨D,dv,read⟩ := sample x (a.2.1.1 x xa)
  obtain_dep ⟨u,g,ud,zu,r,fix,ww,prog⟩ := h.fresh_l Z a iz dv
  obtain_dep ⟨p,_,_,pw⟩ := (show Ra_section_d W F x z w from val)
  have wt := h.gap.inside _ (h.t.inside_l Z)
  have wt' := r.trans W wt w ((h.t.bound_l Z mf).bound_l pw).2
  obtain_dep ⟨v,_,wv⟩ := (r.inject_l Z).1.2.2 w wt'
  have call : Ra_section_d W F x u v := by
    transferₛ from val via (r.delta_l Z) using [ww,prog _ _ mf,fix _ xa,zu,wv,ra_section_delta_l]
  have hit := read u ud v y call xy
  transferₛ from hit via (r.delta_l Z) using [zu,fix _ xa,wv,fix _ ya,dj_observe_delta_l]

/-- 函数在新点的值小于新点时，该值已经在旧壳。 -/
theoremₛ return_l (nf : Rd_entry_d n F P) (xa : M.mem x A)
    (val : Ra_section_d W F x z w) (wz : M.mem w z) : M.mem w A := by
  obtain_dep ⟨G,ng,ret⟩ := h.t.return_l Z nf
  obtain_dep ⟨y,_,xy⟩ := ret.1.2.1 x (a.2.1.1 x xa)
  have ya := a.2.1.2.2 G ng x xa y xy
  have sample := ret.sample_l Z (h.r.stage_l Z) (h.gap.inside _ (h.t.inside_l Z))
    (h.gap.inside _ (h.t.mem_l Z nf)) (h.t.bound_l Z nf) (h.t.base_l Z).closed h.t.tall
  have obs := h.observe_l Z a iz nf sample xa ya val xy
  have single := (obs.resolve_right (fun u => u.1 wz)).2
  exact a.2.1.2.1 .union y y y ya ya ya w (ra_unwrap_l fun t =>
    (single t).trans ⟨fun e => e.elim id id,Or.inl⟩)

/-- 第 i 个临界点以下的序数不再随生成列的延长而增加。 -/
theoremₛ remove_l {l C} (ol : M.IsOrdinal l) (lt : M.MemberSubset l θ) (il : M.mem i l)
    (c : Span l C) (wz : M.mem w z) : M.mem w C ↔ M.mem w A := by
  refine ⟨fun wc => ?_,a.mono_l c (ol.transitive i il) w⟩
  apply Classical.byContradiction
  intro out
  obtain_dep ⟨j,r,H,D,jl,ij,jr,b,v,wd,no⟩ := a.first_l Z h.t ol il c wc out
  obtain_dep ⟨u,ut,ju⟩ := h.r.column.2.1 j (lt j jl)
  have wu : M.mem w u := by
    rcases ij with rfl | ij
    · exact (fn0_function_l k h.r.column).1.2 _ _ _ iz ju ▸ wz
    · exact (h.t.ordinal.mem ut).transitive z (h.r.inc_l Z ij iz ju) _ wz
  obtain_dep ⟨p,ph,F,nf,val⟩ := b.successor_l Z h.t h.degree (h.naturals_l Z) h.r.column v jr ju wd
  exact no (h.return_l Z b ju nf ph val wu)

end YesMetaZFC.SetTheory.InnerModel.Dj_marked_m
