import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeProjectum
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTheoryTruth

/-! # 从统一查询列取出精确小表
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c d f P i a n z t h H D p v w E Q T σ κ θ : M.Domain}
variable {K : M.Domain}

variable (l : M.Models KP) in
/-- 从 κ 上以 f 为参数的整表 Q 读出 (a,p) 的精确理论 t。
核验域 T 容纳全部可能条目。每个条目的真实编号由单射 f 给出。 -/
set_predicate Rg_fragment_d / rg_fragment_m (ω v κ f Q T E a p t) in M using l,l.1 :=
  ⟪a ∈ κ ∧ rd_closed_sat_l(T) ∧ ω ⊆ T ∧ a ⊆ T ∧ t ⊆ T ∧ Co_inj0_d(E,κ,f) ∧
    ∀ z ∈ T, ∃ w ∈ E, ∃ i ∈ κ, rd_triple0_sat_l(w,a,p,z) ∧ rd_entry0_sat_l(w,i,f) ∧
      (z ∈ t ↔ rd_entry0_sat_l(i,v,Q))⟫

theoremₛ rg_fragment_delta_l {d} (ω v κ f Q T E a p t : Term d) :
    (rg_fragment_m ω v κ f Q T E a p t).IsDelta0 :=
  .conj (.mem ..) <| .conj (rd_step_delta_l ..) <| .conj (.atom ..) <| .conj (.atom ..) <|
    .conj (.atom ..) <| .conj (co_inj0_delta_l ..) <| .forallMem _ <| .existsMem _ <|
    .existsMem _ <| .conj (rd_triple0_delta_l ..) <| .conj (rd_entry0_delta_l ..)
      (.iff (.mem ..) (rd_entry0_delta_l ..))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (ot : M.IsOrdinal θ) (tr : M.TransitiveSet X)
    (plot : Rth_plot_d k ω c X θ n H) (read : Rth_reader_d X θ D H v)
    (lev : Rth_level_d k ω c X θ n D σ)
    (ks : M.mem κ σ) (fx : M.mem f X) (line : Rth_at_d D κ f Q) (ex : M.mem E X)
include Z hw ot tr plot read lev ks fx line ex

/-- 所选编号处的答案与较小理论中的条目等价，包括否定答案。 -/
private theoremₛ rg_entry_l (inj : Co_inj0_d E κ f)
    (tab : Rth_table_d k ω c X θ n a p t)
    (we : M.mem w E) (key : Rd_triple_d w a p z) (wi : Rd_entry_d w i f) :
    M.mem z t ↔ Rd_entry_d i v Q := by
  have code := (co_inj0_iff_l k).mp inj
  have hit := read κ (lev.unfold_l.2.1.sub_l ot _ ks) f fx Q line i
  refine (plot.read_l Z hw ot tab (tr _ ex _ we) key).symm.trans (Iff.trans ?_ hit.symm)
  exact ⟨fun wh => ⟨code.1.output_mem_of_pairMember wi,w,wi,wh⟩,
    fun ⟨_,_,ui,uh⟩ => code.2 _ _ _ ui wi ▸ uh⟩

theoremₛ rg_fragment_l (ak : M.mem a κ) (ct : Rd_closed_d T)
    (wt : M.MemberSubset ω T) (at' : M.MemberSubset a T)
    (inj : Co_inj0_d E κ f) (all : ∀ z, M.mem z T → ∃ w, M.mem w E ∧ Rd_triple_d w a p z)
    (tab : Rth_table_d k ω c X θ n a p t) : Rg_fragment_d ω v κ f Q T E a p t := by
  refine ⟨ak,ct,wt,at',tab.bounded_l Z hw ct wt at',inj,fun z zt => ?_⟩
  haveₛ⟨w,we,key⟩ := all z zt
  haveₛ⟨i,ik,wi⟩ := inj.1.2.1 _ we
  exact ⟨w,we,i,ik,key,wi,rg_entry_l Z hw ot tr plot read lev ks fx line ex inj tab we key wi⟩

theoremₛ Rg_fragment_d.sound_l (px : M.mem p X) (tx : M.mem t X)
    (part : Rg_fragment_d ω v κ f Q T E a p t) : M.mem a σ ∧ Rth_at_d D a p t := by
  obtain ⟨ak,ct,wt,at',tt,inj,all⟩ := part
  have as' := (lev.unfold_l.2.1.ordinal_l ot).transitive κ ks _ ak
  haveₛ⟨P,tab⟩ := lev.table_l Z hw a p
  have pt := tab.bounded_l Z hw ct wt at'
  have eq : t = P := by
    refine Z.1.eq_of_same_members _ _ fun z => ?_
    by_cases zt : M.mem z T
    · haveₛ⟨w,we,i,_,key,wi,rel⟩ := all _ zt
      exact rel.trans (rg_entry_l Z hw ot tr plot read lev ks fx line ex inj tab we key wi).symm
    exact iff_of_false (fun h => zt (tt _ h)) (fun h => zt (pt _ h))
  subst P
  exact ⟨as',(lev.entry_l Z hw ot).mpr ⟨lev.unfold_l.2.1.sub_l ot _ as',px,tx,tab⟩⟩

end YesMetaZFC.SetTheory.InnerModel
