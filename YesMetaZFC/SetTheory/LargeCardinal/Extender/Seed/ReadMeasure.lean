import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.Cylinder
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedSingleton

/-! # 由一元支撑读回单种子测度
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e j d P x a A n z F u B B' L s U A' K : M.Domain}

/-- 只沿以 d 为唯一坐标的支撑读取正集。柱集可以缩小到任何正子集。 -/
set_predicate Eo_projection_d / eo_projection_m (ω d L X F U) in M using (Extensional M) :=
  ⟪∀ B, B ∈ U ↔ B ∈ X ∧ B ⊆ d ∧ ∃ z ∈ ω, ∃ n ∈ ω, num0_sat_l[0] (z) ∧
    KP.succ0_sat_l(n,z) ∧ ∃ a, Co_inj0_d(n,L,a) ∧ rd_entry0_sat_l(z,d,a) ∧
      ∃ A ∈ X, Eg_hit_d(F,a,A) ∧ ∀ s ∈ A, ∃ x ∈ B, rd_entry0_sat_l(z,x,s)⟫

private set_predicate Eo_on_d / eo_on_m (z B A) in M :=
  ⟪∀ s ∈ A, ∃ x ∈ B, rd_entry0_sat_l(z,x,s)⟫

private theoremₛ eo_on_delta_l {l} (z B A : Term l) : (eo_on_m z B A).IsDelta0 :=
  .forallMem _ (.existsMem _ (rd_entry0_delta_l ..))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 无需选取超幂的呈示，被动行的一元投影就是原图在 d 处的派生测度。 -/
theoremₛ Eg_trace_d.projection_l (hw : M.IsOmega ω) (ol : M.IsOrdinal L)
    (lx : InnerModel.Ja_value_d P L X) (emb : Ra_delta_map_d k X Y j)
    (crit : Wd_crit_d I X j d e) (dl : M.mem d L) (sub : M.MemberSubset L e)
    (trace : Eg_trace_d ω d L X j F) (seed : Ed_filter_d I j d d U) :
    Eo_projection_d ω d L X F U := by
  intro B
  constructor
  · intro pos
    haveₛ⟨bd,_,bb,_⟩ := (seed _).mp pos
    haveₛ⟨z,zero,zw⟩ := hw.1.1
    haveₛ⟨n,succ,nw⟩ := hw.1.2 _ zw
    haveₛ⟨a,inj,mark⟩ := eg_single_support_l Z (show Num_d 0 z from zero) succ dl
    have zd := hw.subset_limitOrdinal k (crit.limit_l Z emb) _ zw
    haveₛ⟨A,ax,_,hit,point⟩ := seed.cylinder_l Z ol lx emb crit hw trace sub nw inj zd mark pos
    exact ⟨emb.inject.1.input_mem_of_pairMember bb,bd,z,zw,n,nw,zero,succ,a,inj,mark,A,ax,hit,point⟩
  rintro ⟨bx,bd,z,zw,n,nw,_,_,a,inj,zd,A,ax,hit,point⟩
  haveₛ⟨_,A',aa,high⟩ := (trace n nw a inj A ax).mp hit
  haveₛ⟨B',_,bb⟩ := emb.inject.1.2.2 B bx
  have zz := crit.fixed _ (hw.subset_limitOrdinal k (crit.limit_l Z emb) _ zw)
  have new : Eo_on_d z B' A' := by
    transferₛ from (show Eo_on_d z B A from point) via emb.delta
      using [zz,bb,aa,eo_on_delta_l] reading eo_on_sat_l
  haveₛ⟨u,ub,zu⟩ := new a high
  exact (seed _).mpr ⟨bd,B',bb,(fn0_function_l k inj.1).1.2 _ _ _ zu zd ▸ ub⟩

end YesMetaZFC.SetTheory.LargeCardinal
