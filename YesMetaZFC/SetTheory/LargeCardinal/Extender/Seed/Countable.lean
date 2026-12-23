import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.Rows
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureSample
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Truncation

/-! # 扩张子外部可数完备性传到临界点测度
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j d d' f g P i x y a A n z t h H F p α B : M.Domain}
variable {L s U G ρ : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d P α X)
    (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d')
    (seed : Ed_filter_d I j d d U)
include CM oa lx emb crit seed
variable (hw : M.IsOmega ω) (trace : Eg_trace_d ω d L X j F)
    (sub : M.MemberSubset L d')
include hw trace sub

/-- 同一赋值 g 的第零位同时属于原来的所有正集。
不要求整列 G 在 X 内，也不需要扩张子本身是 X 的元素。 -/
theoremₛ Ed_filter_d.countable_l (ol : M.IsOrdinal L) (dl : M.mem d L)
    (cc : Ex_countable_d I ω d L F) : Dj_cc_d ω d U := by
  intro G fg
  haveₛ⟨z,zero,zw⟩ := hw.1.1
  haveₛ⟨f,line,mark⟩ := es_seed_line_l Z (crit.above_omega_l Z hw emb) ol dl zw
  let ρ := envₛ[ω,d,L,F,G,f,z]
  let ψ : BinarySchema 7 := {code := closedₛ set! (A n ω d L F G f z)
    ⟪⌜eo_row_m⌝ₚ(ω,d,L,F,G,f,z,n,A)⟫}
  have read i A : ψ.denote ρ i A ↔ Eo_row_d ω d L F G f z i A := readₛ eo_row_sat_l Z.1 ..
  haveₛ⟨H,fn,choice⟩ := ZFC.uniformize_formula_l I CM ψ ρ (X := ω) (Y := X) (by
    intro n nw
    haveₛ⟨A,ax,row⟩ := seed.row_l Z oa lx emb crit hw trace sub zero line mark fg nw
    exact ⟨A,ax,(read _ _).mpr row⟩)
  have row n A (na : Rd_entry_d n A H) := (read _ _).mp (choice n A na)
  have level : Ef_levels_d ω d H := ⟨⟨X,fn0_of_function_l k fn⟩,fun _ _ h => (row _ _ h).1⟩
  have hit : Es_fiber_d I ω L F H f := by
    refine ⟨fn0_of_function_l k line.1,fun n nw => ?_⟩
    haveₛ⟨A,_,na⟩ := fn.2.2 _ nw
    haveₛ⟨a,fa,af,B,ab,ax⟩ := (row _ _ na).2.1
    exact ⟨A,a,B,na,fa,af,ab,ax⟩
  haveₛ⟨g,gg,all⟩ := cc _ _ level hit
  haveₛ⟨x,xd,zx⟩ := gg.2.1 _ zw
  refine ⟨x,xd,fun i B ib => ?_⟩
  have iw := (fg.bound_l ib).1
  haveₛ⟨n,s,nw⟩ := hw.1.2 i iw
  haveₛ⟨A,t,na,ta,_,tg⟩ := all n nw
  haveₛ⟨y,yb,zy⟩ := (row _ _ na).2.2 i iw s B ib t ta
  haveₛ⟨p,tag,pt⟩ := zy
  exact (fn0_function_l k gg).1.2 _ _ _ ⟨p,tag,tg _ pt⟩ zx ▸ yb

end YesMetaZFC.SetTheory.LargeCardinal
