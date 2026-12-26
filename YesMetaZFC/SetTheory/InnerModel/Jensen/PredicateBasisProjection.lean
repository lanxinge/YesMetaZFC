import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSuccessProjection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformNames
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalLayer

/-! # 用合法输入的低名字取得投射层上的可截取关系 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R g x A h H D α β E B W σ θ K z : M.Domain}
variable {v n w : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl
variable (ht : Ra_height_d θ X) (acc : Ra_acceptable_d k A α)
    (old : Rs_def_d hs (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
    (layer : Rg_level_d k ω c X θ n D σ) (high : Rth_above_d k ω c X θ ω n)
include ht acc old layer high

/-- 投射等于高度时两层相同。严格小于高度时它是内部基数，
故投射层与原层在所有低域上的子集完全一致。 -/
theoremₛ Rg_level_d.subset_l (lb : M.IsLimitOrdinal β) (ly : Ja_value_d A β Y)
    (hy : Ra_height_d σ Y) (ey : M.mem E Y) (wx : M.mem W X) (sub : M.MemberSubset W E) :
    M.mem W Y := by
  have lo : Ra_layer_d A σ Y := ⟨β,lb.1,ly,hy⟩
  have top : Ra_layer_d A θ X := ⟨α,oa,lx,ht⟩
  rcases (layer.theory.prefix_l Z hw oa lx ht hs cl old high layer.wide).1 with eq | card
  · exact top.mono_l Z hw lo (fun _ h => eq.symm ▸ h) _ wx
  have yx := lo.mem_l Z top ((ht _).mpr ⟨card.1,card.2.1⟩)
  exact card.subset_l Z hw oa lx (ra_level_lt_l K oa lb.1 lx ly yx) lb ly hy acc ey wx sub

/-- 只在当前查询确实会用到的三元组上给出低名字。
由此把高一级的任一一元关系写成投射层上可截取关系的投影。 -/
theoremₛ Rk_basis_d.projection_l (basis : Rk_basis_d k ω A θ D σ hs)
    {Δ : M.Domain → Prop} (def' : Rg_def_d hs D σ (n := 1) (fun v => Δ (v 0))) :
    ∃ β Y H, M.IsLimitOrdinal β ∧ Ja_value_d A β Y ∧ Ra_height_d σ Y ∧ M.MemberSubset Y X ∧
      Ra_closed_d H Y ∧ ∀ z, M.mem z Y → (Δ z ↔ ∃ v, M.mem v Y ∧ Rd_entry_d z v H) := by
  haveₛ⟨β,Y,lb,ly,hy,yx,g,prior,Φ,name,cover⟩ := basis
  haveₛ⟨Ψ,test,val⟩ := def'
  let ask := fun w x => Ψ (Fin.cases w (fun _ : Fin 1 => x))
  have matrix : Rs_def_d hs (n := 2) (fun v => ask (v 0) (v 1)) :=
    test.congr_l fun v _ => by
      unfold ask
      apply iff_of_eq
      apply congrArg Ψ
      rowₛ
  haveₛ⟨H,reg⟩ := prior.register_l Z hw oa lx hs cl name matrix yx σ (Ψ := ask)
  have same := fun E ey W wx => layer.subset_l Z hw oa lx hs cl ht acc old high lb ly hy
    (E := E) (W := W) ey wx
  have closed := reg.closed_l Z hw oa lx hs cl prior name matrix ht layer lb ly hy yx same
  exact ⟨β,Y,H,lb,ly,hy,yx,closed,fun z zy =>
    (val (fun _ => z) (fun _ => yx _ zy)).trans
      (reg.projection_l Z hy yx cl.1 closed.1 cover zy)⟩

end YesMetaZFC.SetTheory.InnerModel
