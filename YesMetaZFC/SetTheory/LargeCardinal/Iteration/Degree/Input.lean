import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.Row
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeElementaryMap

/-! # 站间单表查询的双向识别
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j i a b A V n h D q p v w β E : M.Domain}
variable {B T U W ξ ρ τ θ K l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 低于投射时，源中必有正确表。用目标表的唯一性和图的单射性，
从真表正向传递推出对任意整表候选的双向判定。 -/
theoremₛ Ild_move_d.low_l (hw : M.IsOmega ω) (ob : M.IsOrdinal β)
    (src : Rth_level_d k ω c X θ n D ρ) (dst : Rth_level_d k ω e Y β n E τ)
    (inj : M.IsSetInjectionFromTo I j X Y) (move : Ild_move_d j D ρ E τ)
    (ab : Rd_entry_d a b j) (pq : Rd_entry_d p q j) (tv : Rd_entry_d T V j) :
    M.mem a ρ ∧ Rth_at_d D a p T ↔ M.mem b τ ∧ Rth_at_d E b q V := by
  haveₛ⟨low,send⟩ := move _ _ ab
  refine ⟨fun h => ⟨low.mp h.1,send _ _ _ _ pq tv h.2⟩,fun h => ⟨low.mpr h.1,?_⟩⟩
  haveₛ⟨W,wx,line⟩ := src.unfold_l.2.1.2 a (low.mpr h.1) p (inj.1.input_mem_of_pairMember pq)
  haveₛ⟨U,_,wu⟩ := inj.1.2.2 _ wx
  have image := send _ _ _ _ pq wu line
  have left := ((dst.entry_l Z hw ob).mp image).2.2.2
  have eq := left.unique_l Z hw ob ((dst.entry_l Z hw ob).mp h.2).2.2.2
  exact inj.2 _ _ _ (eq ▸ wu : Rd_entry_d W V j) tv ▸ line

/-- 固定三元见证后的存在块，包括先前理论行的单次查询。 -/
theoremₛ Ild_move_d.case_l (hw : M.IsOmega ω) (ob : M.IsOrdinal β)
    (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S)
    (src : Rth_level_d k ω c X θ n D ρ) (dst : Rth_level_d k ω e Y β n E τ)
    (map : Spred_s1map_d I c R e S j sx.1 sy.1) (move : Ild_move_d j D ρ E τ)
    {l : Nat} {φ : Formula 1 (l+3)} (pr : Pr_sigma1_d φ) (cl : φ.FreeClosed)
    {v w : Fin (l+3) → M.Domain} (val : ∀ i, Rd_entry_d (v i) (w i) j) :
    Rg_case_d sx D ρ φ v ↔ Rg_case_d sy E τ φ w := by
  have fn := map.inject.1
  let η : Env (smdl_structure_l I (R := R) sx.1.2.1) (l+3) :=
    ⟨fun i => ⟨v i,fn.input_mem_of_pairMember (val i)⟩,fun _ => ⟨v 0,fn.input_mem_of_pairMember (val 0)⟩⟩
  let ξ : Env (smdl_structure_l I (R := S) sy.1.2.1) (l+3) :=
    ⟨fun i => ⟨w i,fn.output_mem_of_pairMember (val i)⟩,fun _ => ⟨w 0,fn.output_mem_of_pairMember (val 0)⟩⟩
  have sat := (rs_sat_iff_l sx cl η).trans ((map.source _ cl pr η ξ val).trans (rs_sat_iff_l sy cl ξ).symm)
  exact and_congr sat (move.low_l Z hw ob src dst map.inject (val 0) (val 1) (val 2))

theoremₛ Ild_move_d.block_up_l (hw : M.IsOmega ω) (ob : M.IsOrdinal β)
    (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S)
    (src : Rth_level_d k ω c X θ n D ρ) (dst : Rth_level_d k ω e Y β n E τ)
    (map : Spred_s1map_d I c R e S j sx.1 sy.1) (move : Ild_move_d j D ρ E τ)
    {l : Nat} {φ : Formula 1 (l+3)} (pr : Pr_sigma1_d φ) (cl : φ.FreeClosed)
    {v w : Fin l → M.Domain} (val : ∀ i, Rd_entry_d (v i) (w i) j)
    (hit : Rg_block_d sx D ρ φ v) : Rg_block_d sy E τ φ w := by
  haveₛ⟨T,tx,p,px,a,ax,yes⟩ := hit
  haveₛ⟨V,vy,tv⟩ := map.inject.1.2.2 _ tx
  haveₛ⟨q,qy,pq⟩ := map.inject.1.2.2 _ px
  haveₛ⟨b,by',ab⟩ := map.inject.1.2.2 _ ax
  refine ⟨V,vy,q,qy,b,by',?_⟩
  exact (move.case_l Z hw ob sx sy src dst map pr cl (w := Fin.cases b (Fin.cases q (Fin.cases V w)))
    (v := Fin.cases a (Fin.cases p (Fin.cases T v)))
    (Fin.cases ab (Fin.cases pq (Fin.cases tv val)))).mp yes

end YesMetaZFC.SetTheory.LargeCardinal
