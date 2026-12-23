import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.StageCofinalRange
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateStageBoundedColumns

/-! # 临界点截面给出全部新实参的真值
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d f f' P i x a b δ A V n z h H F : M.Domain}
variable {p β E B J L Q T U W G V' W' a' ρ τ θ p' K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act
variable (top : Ru_top_d k ω c X θ d n A ρ kind)
include top
variable (dst : Rth_level_d k ω b Y β n E τ) (keep : Eu_preserve_d ω d L F J A θ E)
    (img : Ra_image_union_d j ρ τ)
    (aa : Rd_entry_d a a' j) (pp : Rd_entry_d p p' j)
    (src : Rth_positive_d k ω c X A ρ a p W) (tab : Rth_positive_d k ω b Y E τ a' p' T)
include dst keep img aa pp src tab

variable (hx : M.mem h X) (gen : Rp_gen_d ω ρ act.quot.source.model kind h)
include hx gen

/-- 用逐点不动的 d 列替代所有阶段。只需把每一列同相应阶段
之间的两个有界包含分别取像，不需要在源内收集阶段界函数。 -/
theoremₛ Eu_action_d.columns_cut_l (ar : M.mem a ρ) (ww : Rd_entry_d W W' j)
    (ff : Rd_entry_d f f' j)
    (cols : Rst_columns_d ρ d f (Rst_true_d k ω act.quot.source.model A ρ kind h a p)) (z : M.Domain) :
    M.mem z T ↔ M.mem z W' ∧ ∃ i, M.mem i d ∧ Rd_entry_d z i f' := by
  have uq := act.quot
  have hw := uq.source.omega
  have fn := act.elementary.inject.1
  have map := act.bounded_l Z
  haveₛ⟨_,crit,_⟩ := act.critical
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  have stage := act.stage_union_l Z top dst keep img aa pp src tab hx gen ar z
  constructor
  · intro zt
    have zw := act.upper_table_l Z top dst keep img aa pp src tab (fun _ h => h) ww _ zt
    haveₛ⟨δ,dr,V,V',vv,view,zv⟩ := stage.mp zt
    haveₛ⟨i,id',high⟩ := cols.1 _ dr
    have ii := crit.fixed _ id'
    have old : ∀ x, M.mem x V → Rd_entry_d x i f := fun x xv => high x ((view _).mp xv)
    have new : ∀ x, M.mem x V' → Rd_entry_d x i f' := by
      have law := map.delta (φ := set! (V i f) ⟪∀ x ∈ V, ⌜rd_entry0_m⌝ₚ(x,i,f)⟫)
        (.forallMem _ (rd_entry0_delta_l ..)) (by closedₛ) envₛ[V,i,f] envₛ[V',i,f'] (by rowₛ)
      simp only [Formula.satisfies_forallMem_iff,rd_entry0_sat_l Z.1] at law
      exact law.mp old
    exact ⟨zw,i,id',new z zv⟩
  rintro ⟨zw,i,id',zi⟩
  haveₛ⟨δ,dr,low⟩ := cols.2 i id'
  have ii := crit.fixed _ id'
  haveₛ⟨V,_,_,vx,_,_,_,view,_⟩ := src.stages_l Z hw oa lx uq.source.model uq.source.amenable
    top.height top.layer top.prior hx (fn.input_mem_of_pairMember pp) ar dr
  haveₛ⟨V',_,vv⟩ := fn.2.2 _ vx
  have old : ∀ x, M.mem x W → Rd_entry_d x i f → M.mem x V :=
    fun x _ hit => (view x).mpr (low x hit)
  have new : ∀ x, M.mem x W' → Rd_entry_d x i f' → M.mem x V' := by
    have law := map.delta (φ := set! (W i f V) ⟪∀ x ∈ W, ⌜rd_entry0_m⌝ₚ(x,i,f) → x ∈ V⟫)
      (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem ..))) (by closedₛ)
      envₛ[W,i,f,V] envₛ[W',i,f',V'] (by rowₛ)
    simp only [Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,
      rd_entry0_sat_l Z.1] at law
    exact law.mp old
  exact stage.mpr ⟨δ,dr,V,V',vv,view,new z zw zi⟩

end YesMetaZFC.SetTheory.LargeCardinal
