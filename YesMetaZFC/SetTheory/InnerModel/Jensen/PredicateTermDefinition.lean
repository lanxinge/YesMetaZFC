import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTermFunction

/-! # 固定等级的有限项求值可由一条内部公式判定

只量化一份属于原层的求值记录。记录逐行复用原程序的判定式，不把原函数图
作为原层的参数，也不要求原层含有自身的真值谓词。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω X R E G c A : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

section
variable {b : Idf_base_m I} (tr : M.TransitiveSet b.X) (hs : Spred_d I c b.X A b.R) {d : Nat}
include tr hs

theoremₛ ra_idf_eq_l (i j : Fin d) : b.defines (fun v => v i = v j) :=
  ra_idf_delta_l Z tr hs (Formula.extensionalEq (.bound i) (.bound j))
    ((Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩) (.atom ..)
    (fun ρ => Formula.satisfies_extensionalEq_iff_eq Z.1 ρ (.bound i) (.bound j))

private theoremₛ ra_idf_has_l (T p x y : Fin d) :
    b.defines (fun v => Ra_tm_has_d (v T) (v p) (v x) (v y)) :=
  ra_idf_delta_l Z tr hs (ra_tm_has_m (.bound T) (.bound p) (.bound x) (.bound y))
    (ra_tm_has_m_freeClosed _ _ _ _ rfl rfl rfl rfl) (ra_tm_has_delta_l ..)
    (fun ρ => ra_tm_has_sat_l Z.1 ρ (.bound T) (.bound p) (.bound x) (.bound y))

private theoremₛ ra_idf_op_l (n : Nat) (p i j : Fin d) :
    b.defines (fun v => Sop_d I n (v p) (v i) (v j)) :=
  ra_idf_delta_l Z tr hs (sop0_m n (.bound p) (.bound i) (.bound j))
    (by simp -implicitDefEqProofs) (sop0_delta_l ..)
    (fun ρ => sop0_sat_l k n ρ (.bound p) (.bound i) (.bound j))

private theoremₛ ra_idf_var_l (p : Fin d) :
    b.defines (fun v => Ra_tm_var_d k b.X (v p)) := by
  have head : b.defines (fun v : Fin (d+2) → M.Domain => Ra_tm_head_d k (v p.succ.succ) (v 1) (v 0)) :=
    ra_idf_delta_l Z tr hs (ra_tm_head_m (.bound p.succ.succ) (.bound 1) .newest)
      (ra_tm_head_m_freeClosed _ _ _ rfl rfl rfl) (ra_tm_head_delta_l ..)
      (fun ρ => ra_tm_head_sat_l k ρ (.bound p.succ.succ) (.bound 1) .newest)
  exact ((head.ex_l Z).ex_l Z).neg_l Z

private theoremₛ ra_idf_union_l (x y : Fin d) :
    b.defines (fun v => Rd_fun_d .union (v x) (v x) (v x) (v y)) :=
  ra_idf_delta_l Z tr hs (rd_graph_m .union (.bound x) (.bound x) (.bound x) (.bound y))
    (rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl) (rd_graph_delta_l ..)
    (fun ρ => rd_graph_sat_l k ρ .union (.bound x) (.bound x) (.bound x) (.bound y))

variable (read : b.reads (fun x y => M.PairMember I x y G))
include read

private theoremₛ ra_idf_line_l (T p x y : Fin d) :
    b.defines (fun v => Ra_tm_line_d k b.X G (v T) (v p) (v x) (v y)) := by
  have base := (ra_idf_var_l Z (b := b) tr hs p).and_l Z (ra_idf_eq_l Z tr hs y x)
  -- 先压入左右子项 a,b。
  let t := T.succ.succ
  let i := x.succ.succ
  let j := y.succ.succ
  have op n := ra_idf_op_l Z (b := b) tr hs n p.succ.succ 1 0
  have const := (op 0).and_l Z (ra_idf_eq_l Z tr hs j 1)
  -- 配对需要两个中间值，复合只需一个。
  have left := ra_idf_has_l Z (b := b) tr hs t.succ.succ 3 i.succ.succ 1
  have right := ra_idf_has_l Z (b := b) tr hs t.succ.succ 2 i.succ.succ 0
  have pair := ra_idf_kpair_l Z (b := b) tr hs j.succ.succ 1 0
  have both := (op 1).and_l Z (((left.and_l Z (right.and_l Z pair)).ex_l Z).ex_l Z)
  have arg := ra_idf_has_l Z (b := b) tr hs t.succ 2 i.succ 0
  have val := ra_idf_has_l Z (b := b) tr hs t.succ 1 0 j.succ
  have comp := (op 2).and_l Z ((arg.and_l Z val).ex_l Z)
  have call := (op 3).and_l Z (read.call_l Z i j)
  have un := (op 4).and_l Z (ra_idf_union_l Z tr hs i j)
  have body := const.or_l Z (both.or_l Z (comp.or_l Z (call.or_l Z un)))
  exact base.or_l Z ((body.ex_l Z).ex_l Z)

theoremₛ ra_idf_tm_l (p x y : Fin d) :
    b.defines (fun v => Ra_tm_d k b.X G (v p) (v x) (v y)) := by
  have line := ra_idf_line_l Z tr hs read (3 : Fin (d+4)) 2 1 0
  have row := ra_idf_has_l Z (b := b) tr hs (3 : Fin (d+4)) 2 1 0
  have run := (((row.imp_l Z line).all_l Z).all_l Z).all_l Z
  have root := ra_idf_has_l Z (b := b) tr hs 0 p.succ x.succ y.succ
  exact (run.and_l Z root).ex_l Z

end

/-- 一个可定义的原始操作给出可定义的统一求值函数。 -/
theoremₛ ra_tm_graph_l (hw : M.IsOmega ω) (tr : M.TransitiveSet X) (cl : Rd_closed_d X)
    (hs : Spred_d I c X A R) (space : M.IsFunctionSpace I E ω X)
    (fn : M.IsSetFunctionFromTo I G X X) (defG : Idf_rel_d I ω X R E G) :
    ∃ H, Ra_tm_graph_d k X G H ∧ Idf_rel_d I ω X R E H := by
  obtain_dep ⟨b,rfl,rfl,rfl,rfl,read⟩ := Idf_rel_d.unpack_l I hw space defG
  have pair := ra_idf_kpair_l Z (b := b) tr hs (2 : Fin 4) 1 0
  have app := ra_idf_tm_l Z tr hs read (1 : Fin 4) 0 3
  have copy := (((pair.ex_l Z).ex_l Z).neg_l Z).and_l Z (ra_idf_eq_l Z tr hs 0 1)
  have test : b.test (Ra_tm_at_d k b.X G) := (((pair.and_l Z app).ex_l Z).ex_l Z).or_l Z copy
  have all := ra_tm_at_total_l Z tr cl fn
  obtain_dep ⟨H,defH,hf,row⟩ := ra_idf_function_l Z test
    (fun q qx => (all q qx).imp (fun _ h => ⟨h.1,h.2.1⟩)) (by
      intro q y z qx _ _ hy hz
      obtain_dep ⟨_,_,_,eq⟩ := all q qx
      exact (eq y hy).symm.trans (eq z hz))
  exact ⟨H,⟨hf,row⟩,defH⟩

end YesMetaZFC.SetTheory.InnerModel
