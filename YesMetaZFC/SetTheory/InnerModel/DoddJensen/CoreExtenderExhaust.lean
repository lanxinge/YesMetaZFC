import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderPull
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreDescentReflection
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreCountableHull

/-! # 长扩张最早下降界的可数分解

在 K 的反射层中逐项纳入下降函数。坍塌保持这列函数的全部比较矩阵，故
最小性迫使下降界的原像等于自身。每一步的迹在坍塌后仍是 K 中的 κ 小集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω B j : M.Domain}
section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
variable {κ α β F T r δ : M.Domain} (chain : Dj_long_chain_d k ω κ r δ α F T)
include hw chain

/-- 原函数列只需逐项被捕获，无需把列本身放入壳。 -/
theoremₛ Dj_long_chain_d.pull_rows_l (m : Lr_map_d k ω B j [])
    (core : ∀ x, M.mem x B → Dj_core_d k ω x)
    (fixed : ∀ i, M.mem i κ → Rd_entry_d i i j) (kk : Rd_entry_d κ κ j)
    (ba : Rd_entry_d β α j) (hit : ∀ i f, Rd_entry_d i f F → ∃ g, Rd_entry_d g f j) :
    ∃ G, Dj_long_chain_d k ω κ r δ β G T ∧
      ∀ i g, Rd_entry_d i g G → ∃ f, Rd_entry_d i f F ∧ Rd_entry_d g f j := by
  obtain_dep ⟨_,_,_,_,_,tr,src,dst,map,_⟩ := m.graph
  obtain_dep ⟨P,fn⟩ := chain.2.1
  obtain_dep ⟨G,gn,row⟩ := dj_preimage_rows_l Z m fn hit
  refine ⟨G,⟨chain.1,⟨B,gn⟩,?_,?_⟩,row⟩
  · intro i g ig
    obtain_dep ⟨f,if',gf⟩ := row i g ig
    exact ⟨core g (m.src_l gf),(map.function_l Z hw m.trans tr src dst kk ba gf).mpr (chain.2.2.1 i f if').2⟩
  intro i n a b x y s ia nb ix ny
  obtain_dep ⟨f,if',af⟩ := row i a ia
  obtain_dep ⟨g,ng,bg⟩ := row n b nb
  obtain_dep ⟨U,V,uv,yx,lt⟩ := chain.2.2.2 i n f g x y s if' ng ix ny
  exact ⟨U,V,uv,yx,dj_order_preimage_l Z hw m fixed ba kk af bg
    (chain.2.2.1 i f if').2 (chain.2.2.1 n g ng).2 lt⟩

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
local_alias "o" => (⟨ω,dj_core_ordinal_l Z ω (hw.isOrdinal k)⟩ : D.Domain)
include hw
variable {r δ : M.Domain}

theoremₛ Dj_long_desc_d.exhaust_l {v a : D.Domain} (inf : D.IsInfiniteCardinal J o v)
    (oa : M.IsOrdinal a.val) (desc : Dj_long_desc_d k ω v.val r δ a.val)
    (first : ∀ b, M.mem b a.val → ¬ Dj_long_desc_d k ω v.val r δ b) :
    Dj_exhaust_d k ω v.val a.val := by
  obtain_dep ⟨F,T,h⟩ := desc
  obtain_dep ⟨L,fn⟩ := h.2.1
  obtainₛ P,space := ⟪v ⟶ a⟫ using J via W
  have inside : Fn0_d ω P.val F := by
    apply fn.retarget_l
    intro i f edge
    obtain ⟨cf,ff⟩ := h.2.2.1 i f edge
    exact (space ⟨f,cf⟩).mpr (dj_function_read_l Z hw ff)
  obtain_dep ⟨N,p,b,m,core,fix,kk,ba,ex,hit⟩ := dj_countable_hull_l C hw inf a inside
  obtain_dep ⟨G,low,_⟩ := h.pull_rows_l Z hw m core fix kk ba hit
  have eq := (dj_ordinal_preimage_l Z hw m ba oa).resolve_right
    (fun lt => first b lt ⟨G,T,low⟩)
  exact eq ▸ ex

end YesMetaZFC.SetTheory.InnerModel
