import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveTailTest

/-! # 两个测度操作沿逆坍塌交换

先由壳的闭性取出候选答复的原像，再把单点判定逐个搬到坍塌列。
最后只在小层核对这份答复确为相应实际运算的值。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Dj_reduced_m
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} {ω η B d X U θ T V W Y P n m l F G F₀ G₀ U₀ Y₀ P₀ : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {h : Dj_marked_m k ω η B d X U θ T V W Y P n} (r : Dj_reduced_m h l)
include r

theoremₛ sample_l {ret : Bool} (mf : Rd_entry_d m F P) (mg : Rd_entry_d m G P)
    (le : M.mem m n ∨ m = n) (sample : Dj_sampled_d ret V W F G)
    (comm : Ra_comm_d r.e F₀ F) (gn : Fn0_d r.R r.R G₀)
    (back : ∀ ⦃x y⦄, M.mem x r.R → Dj_late_answer_d ret l r.c r.R F₀ x y → Rd_entry_d x y G₀) :
    Ra_comm_d r.e G₀ G := by
  intro x a y b xa xy ab
  have aa := r.onto.1.1.output_mem_of_pairMember xa
  have ba := r.span.2.1.lower_l Z h.t h.degree mg le aa ab
  obtain_dep ⟨v,_,vb⟩ := r.onto.2 b ba
  have xr := (gn.bound_l xy).1
  obtain_dep ⟨p,pa,tag⟩ := r.span.2.1.2.1.pair_l k aa ba
  obtain_dep ⟨i,il,tail⟩ := r.late_l Z pa
  suffices ans : Dj_late_answer_d ret l r.c r.R F₀ x v from
    (fn0_function_l k gn).1.2 x v y (back xr ans) xy ▸ vb
  refine ⟨i,il,?_⟩
  rintro j z w jl ji jz ⟨q,qr,xz,qw⟩
  obtain_dep ⟨A,c,pc⟩ := tail j jl ji
  obtain ⟨ac,bc⟩ := c.2.1.unpair_l Z h.t h.degree pc tag
  obtain_dep ⟨u,ju,zu⟩ := r.original_l Z jz
  obtain_dep ⟨s,sw,qs⟩ := (r.delta_l Z).inject.1.2.2 q qr
  have au : KPair_d M s a u := by
    transferₛ from xz via (r.delta_l Z).delta using [qs,xa,zu,kpair0_delta_l] reading kpair0_sat_l
  obtain_dep ⟨t,_,st⟩ := (h.t.bound_l Z mf).2.1 s sw
  have wt := comm q s w t qs qw st
  have hit := h.observe_l Z c ju mf sample ac bc ⟨s,sw,au,st⟩ ab
  transferₛ from hit via (r.delta_l Z).delta using [zu,xa,wt,vb,dj_observe_delta_l]

variable (u : Ra_measured_m k ω r.β U₀ r.R Y₀ P₀)
  (read : Dj_tail_read_d l r.c r.β U₀ Y₀)
  (mf : Rd_entry_d m F P) (mg : Rd_entry_d m G P) (le : M.mem m n ∨ m = n)
  (mf' : Rd_entry_d m F₀ P₀) (comm : Ra_comm_d r.e F₀ F)
include u read mf mg le mf' comm

theoremₛ quant_l (q : Ra_qgraph_d θ V W F G) (q' : Ra_qgraph_d r.β U₀ r.R F₀ G₀) :
    Ra_comm_d r.e G₀ G := by
  have src := q.sample_l Z (h.r.stage_l Z) (h.gap.inside _ (h.t.inside_l Z))
    (h.gap.inside _ (h.t.mem_l Z mf)) (h.t.bound_l Z mf) (h.t.base_l Z).trans
  exact r.sample_l Z mf mg le src comm q'.1 fun _ _ xr ans =>
    ans.quant_l Z u mf' r.column read xr q'

theoremₛ return_l (q : Ra_rgraph_d θ V W F G) (q' : Ra_rgraph_d r.β U₀ r.R F₀ G₀) :
    Ra_comm_d r.e G₀ G := by
  have src := q.sample_l Z (h.r.stage_l Z) (h.gap.inside _ (h.t.inside_l Z))
    (h.gap.inside _ (h.t.mem_l Z mf)) (h.t.bound_l Z mf) (h.t.base_l Z).closed h.t.tall
  exact r.sample_l Z mf mg le src comm q'.1 fun _ _ xr ans =>
    ans.return_l Z u mf' r.column read xr r.limit.1
      (fun _ _ _ _ => r.inc_l Z) (fun _ => r.cofinal_l Z) q'

end YesMetaZFC.SetTheory.InnerModel.Dj_reduced_m
