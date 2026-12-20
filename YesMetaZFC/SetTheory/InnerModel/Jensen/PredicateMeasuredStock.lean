import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredArguments

/-! # 以测度程序的限制图作代表

Ξ 收集固定等级的程序截面在小定义域上的实际图。换到另一个定义域时
保留同一张全图和同一个参数，故两份限制在公共部分逐点相等。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {ω d U W Y P n Ξ f v : M.Domain}

variable (e : Extensional M) in
set_predicate Ra_measured_stock_d / ra_measured_stock_m (W Y P n Ξ) in M using e :=
  ⟪∀ f, f ∈ Ξ ↔ f ∈ Y ∧ ∃ F, rd_entry0_sat_l(n,F,P) ∧ ∃ p ∈ W, ∀ i y,
    rd_entry0_sat_l(i,y,f) → Ra_section_d(W,F,p,i,y)⟫

theoremₛ ra_measured_stock_l (Z : M.Models ZF) (W Y P n : M.Domain) :
    ∃ Ξ, Ra_measured_stock_d W Y P n Ξ := by
  obtainₛ Ξ,read := ⟪f ∈ Y | ∃ F, rd_entry0_sat_l(n,F,P) ∧ ∃ p ∈ W, ∀ i y,
    rd_entry0_sat_l(i,y,f) → Ra_section_d(W,F,p,i,y)⟫
  exact ⟨Ξ,read⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
variable (t : Ra_measured_m k ω d U W Y P)
include t

theoremₛ Ra_measured_m.apply_l (nw : M.mem n ω) (vw : M.mem v W) (fw : M.mem f W) (fn : Fn0_d v W f) :
    ∃ u, Ra_calc_d W P n u ∧ ∀ ⦃i y⦄, Rd_entry_d i y f → u i = y := by
  obtain_dep ⟨p,pw,read⟩ := t.base.apply_l Z t.omega t.old t.layer t.rank t.order t.model vw fw fn
  obtain_dep ⟨u,cu,run⟩ := t.run_l Z (t.var_l Z nw) pw
  have b := t.base_l Z
  exact ⟨u,cu,fun i y iy => (run i (b.trans v vw i (fn.bound_l iy).1)).unique_l Z
    b.trans b.closed t.base.functions_l.1 (read i y iy)⟩

namespace Ra_measured_stock_d
variable (s : Ra_measured_stock_d W Y P n Ξ)
include s

omit t in
theoremₛ sub_l : M.MemberSubset Ξ Y := fun _ h => ((s _).mp h).1

theoremₛ program_l (fa : M.mem f Ξ) :
    ∃ u, Ra_calc_d W P n u ∧ ∀ ⦃i y⦄, Rd_entry_d i y f → u i = y := by
  obtain_dep ⟨_,F,nf,p,pw,val⟩ := (s _).mp fa
  have nw := (t.ops.bound_l nf).1
  obtain_dep ⟨q,cq,pair⟩ := (t.constant_l Z nw pw).pair_l Z t (t.var_l Z nw)
  obtain_dep ⟨u,cu,vu⟩ := cq.map_l Z t nf
  refine ⟨u,cu,?_⟩
  intro i y iy
  obtain_dep ⟨w,ww,tag,wy⟩ := val i y iy
  have iw := (tag.mem_l M (t.base_l Z).trans ww).2
  exact (fn0_function_l k (t.bound_l Z nf)).1.2 _ _ _ (vu i iw) (kpair_unique_l M Z.1 tag (pair i) ▸ wy)

variable (vw : M.mem v W)
include vw

theoremₛ admit_l (nw : M.mem n ω) (fw : M.mem f W) (fn : Fn0_d v W f) : M.mem f Ξ := by
  obtain_dep ⟨u,⟨A,na,p,pw,eval⟩,val⟩ := t.apply_l Z nw vw fw fn
  exact (s f).mpr ⟨(ja_step_spec_l K t.step).2.1 f fw,A,na,p,pw,
    fun i _ iy => val iy ▸ eval i ((t.base_l Z).trans v vw i (fn.bound_l iy).1)⟩

theoremₛ realize_l {u} (cu : Ra_calc_d W P n u) :
    ∃ f, M.mem f Ξ ∧ Fn0_d v W f ∧ ∀ i, M.mem i v → Rd_entry_d i (u i) f := by
  obtain_dep ⟨F,nf,p,pw,run⟩ := cu
  have fn := t.bound_l Z nf
  have sub := (ja_step_spec_l K t.step).2.1
  have iw := (t.base_l Z).trans v vw
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ ra_section_m (.bound 2) (.bound 3) (.bound 4) .newest (.bound 1)
    delta0 := deltaₛ ra_section_delta_l .. }
  let ρ : Env M 3 := ⟨Fin.cases W (Fin.cases F (fun _ => p)),fun _ => W⟩
  have read i y : φ.denote ρ y i ↔ Ra_section_d W F p i y := readₛ ra_section_sat_l Z.1 ..
  obtain_dep ⟨f,fy,ff,rows⟩ := ja_uniform_l Z t.next t.outer (sub _ vw) (t.inside_l Z) φ ρ
    (Fin.cases (t.inside_l Z) (Fin.cases (t.mem_l Z nf) (fun _ => sub p pw))) (by
      intro i iv
      obtain_dep ⟨_,_,_,e⟩ := run i (iw i iv)
      exact ⟨u i,(fn.bound_l e).2,(read i _).mpr (run i (iw i iv))⟩)
  have apply i y h := (read i y).mp (rows i y h)
  refine ⟨f,(s f).mpr ⟨fy,F,nf,p,pw,apply⟩,ff,fun i iv => ?_⟩
  obtain_dep ⟨y,_,iy⟩ := ff.2.1 i iv
  obtain_dep ⟨_,_,pair,edge⟩ := apply i y iy
  exact ((Ra_section_d.read_l k fn pair edge).mp (run i (iw i iv))).symm ▸ iy

end Ra_measured_stock_d
end YesMetaZFC.SetTheory.InnerModel
