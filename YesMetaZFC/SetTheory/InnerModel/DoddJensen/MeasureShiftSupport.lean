import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCopyTail
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureFiniteGeneration
import YesMetaZFC.Model.SetTheory.EM.ShiftTerms

/-! # 把临界点列上的表示化为实际的指标支撑
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X U α L Q G K V o c R δ Y W d T j N B : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Ideal

namespace Dj_history_d
variable (h : Dj_history_d k κ X U α L Q G K V)
  (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x o)
  (so : Dj_at_d Q K V o κ X U c R) (top : Dj_at_d Q K V δ δ Y W d T)
  (oj : It_map_d G o δ j)
include h top

theoremₛ indices_l :
    ∃ N, Fn0_d δ δ N ∧ M.IsRestrictionOf I N K δ := by
  obtainₛ N, res := ⟪K ↾ δ⟫ using I
  have sub := h.diagram.order.ordinal.transitive δ ((h.index_domain δ).mpr ⟨δ,top.1⟩)
  have dom := res.isDomainOf h.index_domain sub
  have fn : M.IsSetFunctionFromTo I N δ δ := by
    refine ⟨res.isSetFunction h.index_function,dom,fun i id' => ?_⟩
    obtain_dep ⟨x,ix⟩ := (dom i).mp id'
    exact ⟨x,h.index_lt_l Z id' ((res.2 i x).mp ix).2 top.1,ix⟩
  exact ⟨N,fn0_of_function_l k fn,res⟩

variable (rn : M.IsRestrictionOf I N K δ)
include rn

theoremₛ seed_indices_l {n t} (seq : Dj_seeds_d Z K δ δ n t) :
    ∃ r, Fn0_d n δ r ∧ Cp0_d n δ δ r N t := by
  have od := (h.stages _ _ _ _ _ _ top).1.ordinal
  obtainₛ r, fr, read := ⟪a ∈ n ↦ i ∈ δ | ∃ x ∈ δ,
    rd_entry0_sat_l(a,x,t) ∧ rd_entry0_sat_l(i,x,N)⟫ using I
  case total =>
    intro a an
    obtain_dep ⟨x,xd,ax⟩ := seq.1.2.1 a an
    obtain_dep ⟨i,id',ix⟩ := seq.2.2 a x ax
    exact ⟨i,x,xd,ax,(rn.2 i x).mpr ⟨id',ix⟩⟩
  case unique =>
    rintro a _ i j ⟨x,_,ax,ix⟩ ⟨y,_,ay,jy⟩
    obtain rfl := (fn0_function_l k seq.1).1.2 a x y ax ay
    obtain ⟨id',ik⟩ := (rn.2 i x).mp ix
    obtain ⟨jd,jk⟩ := (rn.2 j x).mp jy
    rcases od.compare_eq_l Z.1 id' jd with eq | lt | gt
    · exact eq
    · exact (KP.mem_irrefl_d k x (h.index_lt_l Z lt ik jk)).elim
    · exact (KP.mem_irrefl_d k x (h.index_lt_l Z gt jk ik)).elim
  case bound => exact fun _ _ _ ⟨x,_,_,ix⟩ => ((rn.2 _ x).mp ix).1
  refine ⟨r,fn0_of_function_l k fr,seq.1,fun a an => ?_⟩
  obtain_dep ⟨i,id',ai⟩ := fr.2.2 a an
  obtain_dep ⟨_, x,xd,ax,ix⟩ := (read a i).mp ai
  exact ⟨i,id',x,xd,ai,ix,ax⟩

include hw zero so oj

theoremₛ term_l (ran : M.IsRangeOf I B j) {x} (xy : M.mem x Y) :
    ∃ p, Fs_term_d Z ω δ Y N B x p := by
  obtain_dep ⟨_, n, nw, P, px, F, fx, s, F', _, sp, fn, seeds, ff, sx⟩ :=
    h.supported_l Z hw zero top oj xy
  obtain_dep ⟨r,fr,comp⟩ := h.seed_indices_l Z top rn seeds
  obtainₛ p, rp := ⟪ranₛ(r)⟫ via (fn0_function_l k fr)
  have src := (h.stages _ _ _ _ _ _ so).1
  obtain_dep ⟨_, oa, lx⟩ := src.level
  obtain_dep ⟨A,ax,range⟩ := (ja_value_closed_l (ZF.models_kpi_l Z) oa lx).1.exists_l k .range fx fx fx
  have fa := fn.retarget_l (C := A) fun a y ay => (range y).mpr ⟨a,ay⟩
  have m := h.arrow_function_l oj so top
  obtain_dep ⟨D,dy,ad⟩ := m.2.2 A ax
  obtain_dep ⟨P',_,pp⟩ := m.2.2 P px
  have fd := (h.fn_image_l Z oj so top pp ad ff).mp fa
  obtain_dep ⟨_,_,ly⟩ := (h.stages _ _ _ _ _ _ top).1.level
  exact ⟨p,n,nw,r,s,P',F',(ran _).mpr ⟨F,ff⟩,fr,rp,comp,h.tuple_space_l Z oj so top hw nw sp pp,
    fd.mono_target_l (ja_value_trans_l (ZF.models_kpi_l Z) ly D dy),sx⟩

end Dj_history_d

end YesMetaZFC.SetTheory.InnerModel
