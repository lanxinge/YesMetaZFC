import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.Valuation

/-! # 正次数商的基本运算闭包
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S d P i x y b r n z t H F q p u w : M.Domain}
variable {m B J L Q s U G p' K : M.Domain}

variable {kind : Ru_kind M}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

variable (u1 : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S kind)
include Z u1

/-- 先在源中逐点执行指定的 rud 运算，再把代表的值读为商中的运算结果。 -/
theoremₛ Eu_quot_d.rud_l : Rd_closed_d Y := by
  intro op r s t ry sy ty z val
  haveₛ⟨_,_,_,lx,_⟩ := u1.order
  haveₛ⟨p,_,pr⟩ := u1.collapse.onto _ ry
  haveₛ⟨q,_,qs⟩ := u1.collapse.onto _ sy
  haveₛ⟨u,_,ut⟩ := u1.collapse.onto _ ty
  let ps : Fin 3 → M.Domain := Fin.cases p (Fin.cases q (fun _ => u))
  let v : Fin 3 → M.Domain := Fin.cases r (Fin.cases s (fun _ => t))
  have names : ∀ i, Rd_entry_d (ps i) (v i) J := by rowₛ
  let Φ := fun w : Fin 4 → M.Domain => Rd_fun_d op (w 1) (w 2) (w 3) (w 0)
  let φ : Formula 1 4 := rd_graph_m op (.bound 1) (.bound 2) (.bound 3) .newest
  have sat (ρ : Env M 4) : Formula.satisfies ρ φ ↔ Φ ρ.bound := rd_graph_sat_l k ..
  have def' : Rs_def_d u1.source.model Φ := by
    haveₛ⟨x,xx⟩ := u1.source.model.1.2.1
    exact rs_delta_l Z u1.source.model (n := 4) (m := 0) (ja_value_trans_l K lx)
      ⟨Fin.elim0,fun _ => x⟩ (fun i => i.elim0) φ (rd_graph_delta_l ..)
      (rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl) (fun _ => rd_graph_sat_l k ..)
  haveₛ⟨p',y,py,hit⟩ := u1.choose_l Z names def' fun _ inside =>
    u1.source.amenable.1.exists_l k op (inside 0) (inside 1) (inside 2)
  have vals : ∀ i, Rd_entry_d ((Fin.cases p' ps : Fin 4 → M.Domain) i)
      ((Fin.cases y v : Fin 4 → M.Domain) i) J := Fin.cases py names
  have read := (u1.read_l Z vals φ (rd_graph_delta_l ..)
    (rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl) (Φ := Φ) sat).mpr hit
  exact rd_fun_unique_l Z.1 read val ▸ (u1.collapse.function.bound_l py).2

end YesMetaZFC.SetTheory.LargeCardinal
