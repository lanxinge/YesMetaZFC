import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNextTest

/-! # 相邻测试等级间的统一编译

旧求值表和新选择表都只是地模型里的图。编译时以旧程序为子程序，
比较候选解时按需读取规范序的局部初段。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A α X γ L c R E G H p q x y : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 已知返回值时，测试通过就等同于该值非空。 -/
theoremₛ Ra_pos_d.read_l {l : M.Models KP} (tr : M.TransitiveSet X) (fn : M.IsSetFunctionFromTo (kp_pair_l l) H X X)
    (pair : KPair_d M q p x) (qy : Rd_entry_d q y H) :
    Ra_pos_d X H p x ↔ ∃ z, M.mem z y := by
  constructor
  · rintro ⟨r,_,v,_,code,rv,z,_,zv⟩
    obtain rfl := kpair_unique_l M l.1 pair code
    obtain rfl := fn.1.2 _ _ _ qy rv
    exact ⟨z,zv⟩
  · rintro ⟨z,zy⟩
    have yx := fn.output_mem_of_pairMember qy
    exact ⟨q,fn.input_mem_of_pairMember qy,y,yx,pair,qy,z,tr _ yx z zy,zy⟩

section
variable {b : Idf_base_m I} (tr : M.TransitiveSet b.X) (hs : Spred_d I c b.X A b.R)
  (read : b.reads (fun q y => M.PairMember I q y H))
include tr hs read

theoremₛ ra_idf_pos_l : b.test (Ra_pos_d b.X H) := by
  -- 从左到右依次是 y,q,p,x。
  have pair := ra_idf_kpair_l Z (b := b) tr hs (1 : Fin 4) 2 3
  have val := read.call_l Z (1 : Fin 4) 0
  have hit := (ra_idf_mem_l Z (b := b) tr hs (0 : Fin 5) 1).ex_l Z
  exact ((pair.and_l Z (val.and_l Z hit)).ex_l Z).ex_l Z

theoremₛ ra_idf_next_l (order : b.test (fun x y => Rd_entry_d x y L)) :
    b.test (Ra_next_d b.X L H) := by
  have pos := ra_idf_pos_l Z tr hs read
  -- 排除所有更早的成功者后再把标签接在外面。
  have min := ((order.use_l (0 : Fin 4) 3).imp_l Z ((pos.use_l 1 0).neg_l Z)).all_l Z
  have win := (pos.use_l (0 : Fin 3) 2).and_l Z min
  have tag (n : Nat) := ra_idf_tag_l Z (b := b) tr hs n (1 : Fin 3) 0
  exact (((tag 0).and_l Z (read.call_l Z 0 2)).ex_l Z).or_l Z (((tag 1).and_l Z win).ex_l Z)

end

/-- 已知本级的统一求值程序，就能编译下一级的全域原始操作。 -/
theoremₛ ra_jump_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : Ja_value_d A α X)
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X L) (hs : Spred_d I c X A R)
    (space : M.IsFunctionSpace I E ω X) (fn : M.IsSetFunctionFromTo I H X X)
    (defH : Idf_rel_d I ω X R E H) : ∃ F, Ra_jump_d k X L H F ∧ Idf_rel_d I ω X R E F := by
  obtain_dep ⟨b,rfl,rfl,rfl,rfl,read⟩ := Idf_rel_d.unpack_l I hw space defH
  have tr := ja_value_trans_l K lev
  have wo := (ra_order_coherence_l K og ord).2.1
  have order := ra_idf_order_l Z (b := b) oa lev og ord hs
  have next := ra_idf_next_l Z tr hs read order
  obtain_dep ⟨F,defF,ff,val⟩ := ra_idf_answer_l Z tr (ja_value_closed_l K oa lev).1 hs next
    (fun _ _ _ _ xx yx => Ra_next_d.unique_l k wo fn xx yx)
  exact ⟨F,⟨ff,val⟩,defF⟩

end YesMetaZFC.SetTheory.InnerModel
