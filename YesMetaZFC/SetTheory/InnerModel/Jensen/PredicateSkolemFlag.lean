import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSelection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange

/-! # 一级测试的规范选值

将默认值、公式、输入槽及参数列打包为一个底层对象。回答是成功时的单点集
或失败时的空集。定义域是整个底层，非四元组输入自动失败。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A α X γ L c R E G q x : M.Domain}

variable (k : M.Models KP) in
set_predicate Ra_sw_query_d / ra_sw_query_m (A X L q x) in M using k,k.1 :=
  ⟪∃ u ∈ X, ∃ a ∈ X, ∃ i ∈ X, ∃ s ∈ X, Rd_quad_d(q,u,a,i,s) ∧ Ra_sw_val_d(A,X,L,u,a,i,s,x)⟫

variable (k : M.Models KP) in
set_predicate Ra_sw_flag_d / ra_sw_flag_m (A X L G) in M using k,k.1,(kp_pair_l k) :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(G,X,X) ∧
    ∀ q y, rd_entry0_sat_l(q,y,G) → ∀ x, x ∈ y ↔ x ∈ X ∧ Ra_sw_query_d(A,X,L,q,x)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Ra_sw_query_d.unique_l {l : M.Models KP} {y}
    (v : Ra_sw_query_d l A X L q x) (w : Ra_sw_query_d l A X L q y)
    (wo : M.IsSetCodedWellOrder (kp_pair_l l) L X) : x = y := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,p,h⟩ := v
  obtain_dep ⟨_,_,_,_,_,_,_,_,r,g⟩ := w
  obtain ⟨rfl,rfl,rfl,rfl⟩ := p.unique_l r
  exact h.unique_l g wo

/-- 对合法参数，这个全函数精确实现原来的部分选值。 -/
theoremₛ Ra_sw_flag_d.decode_l {l : M.Models KP} {u a i s y}
    (flag : Ra_sw_flag_d l A X L G) (tr : M.TransitiveSet X)
    (code : Rd_quad_d q u a i s) (qy : Rd_entry_d q y G) :
    Ra_answer_d X y (Ra_sw_val_d l A X L u a i s) := by
  have ⟨ux,ax,ix,sx⟩ := code.mem_l tr (flag.1.input_mem_of_pairMember qy)
  intro z
  refine (flag.2 q y qy z).trans (and_congr_right fun _ => ⟨?_,?_⟩)
  · rintro ⟨_,_,_,_,_,_,_,_,v,h⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := code.unique_l v
    exact h
  · exact fun h => ⟨u,ux,a,ax,i,ix,s,sx,code,h⟩

variable (oa : M.IsOrdinal α) (hx : Ja_value_d A α X)
  (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X L) (hs : Spred_d I c X A R)
include Z oa hx og ord hs

/-- 无须把规范序放入 X。调用一次规范选值的图由 X 上的固定 Σ₁ 模板读取。 -/
private theoremₛ ra_sw_query_test_l (b : Idf_base_m I) (bx : b.X = X) (br : b.R = R) :
    b.test (Ra_sw_query_d k A X L) := by
  subst X R
  let P (v : Fin 5 → M.Domain) := Ra_sw_val_d k A b.X L (v 1) (v 2) (v 3) (v 4) (v 0)
  have eval : b.defines P := ra_idf_template_l Z hs pr_skw_m pr_skw_closed_l
    (pr_skw_read_l Z oa hx og ord hs (fun _ _ => Iff.rfl))
  have ask := eval.rename_l (fun i => [(5 : Fin 6),3,2,1,0].get i)
  have pack := ra_idf_quad_l Z (b := b) (ja_value_trans_l K hx) hs (4 : Fin 6) 3 2 1 0
  exact ((((pack.and_l Z ask).ex_l Z).ex_l Z).ex_l Z).ex_l Z

/-- 形成实际的全函数图，连同判定其图关系的内部程序。 -/
theoremₛ ra_sw_flag_l (hw : M.IsOmega ω) (space : M.IsFunctionSpace I E ω X) :
    ∃ G, Ra_sw_flag_d k A X L G ∧ Idf_rel_d I ω X R E G := by
  obtain_dep ⟨b,rfl,rfl,rfl,rfl,_⟩ := Idf_rel_d.unpack_l I hw space (idf_rel_self_l I Z hw X R space)
  have one : ∀ ⦃q x y⦄, M.mem q b.X → M.mem x b.X → M.mem y b.X →
      Ra_sw_query_d k A b.X L q x → Ra_sw_query_d k A b.X L q y → x = y := by
    intro q x y _ _ _ v w
    exact v.unique_l w (ra_order_coherence_l K og ord).2.1
  have test := ra_sw_query_test_l Z oa hx og ord hs b rfl rfl
  obtain_dep ⟨G,defG,fn,read⟩ := ra_idf_answer_l Z (ja_value_trans_l K hx)
    (ja_value_closed_l K oa hx).1 hs test one
  exact ⟨G,⟨fn,read⟩,defG⟩

end YesMetaZFC.SetTheory.InnerModel
