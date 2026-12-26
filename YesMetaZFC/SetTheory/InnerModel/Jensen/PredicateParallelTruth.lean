import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelFamily
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelEntry

/-! # 用共同截面函数认回变参数真表
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j f i y a b A n z h D u v E B : M.Domain}
variable {B' Q T A' ρ θ K l : M.Domain}

/-- 在实参 u 处取界 i 与参数 y，再询问 z 是否为该表的真条目。 -/
def Rj_query_d (l : M.Models KP) (ω c X : M.Domain) (g : Ru_kind M)
    (Φ Ψ : M.Domain → M.Domain → Prop) (u z : M.Domain) : Prop :=
  ∃ i, M.mem i X ∧ ∃ y, M.mem y X ∧ (Φ u i ∧ Ψ u y) ∧ Rk_line_d l ω c X g i y z

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {sx : Spred_d I c X A R} {sy : Spred_d I e Y B S}
    {g h : Ru_kind M} (lang : Rj_lang_d k X Y j g h)
    {Φ Ψ Φ' Ψ' : M.Domain → M.Domain → Prop}
include Z lang

/-- 两个参数都允许由同级的外部函数给出。 -/
theoremₛ Rj_lang_d.query_l (hw : M.IsOmega ω) (lx : Ra_level_d A' X) (ly : Ra_level_d B' Y)
    (cx : Ra_closed_d A X) (cy : Ra_closed_d B Y) (low : g.low X) (sub : h.low Y)
    (first : Rj_def_d sx sy j g h (l := 2) (fun v => Φ (v 0) (v 1)) (fun v => Φ' (v 0) (v 1)))
    (second : Rj_def_d sx sy j g h (l := 2) (fun v => Ψ (v 0) (v 1)) (fun v => Ψ' (v 0) (v 1))) :
    Rj_def_d sx sy j g h (l := 2)
      (fun v => Rj_query_d k ω c X g Φ Ψ (v 0) (v 1)) (fun v => Rj_query_d k ω e Y h Φ' Ψ' (v 0) (v 1)) := by
  have row := lang.line_l Z hw lx ly sx sy cx cy low sub
  have a := first.rename_l (fun i => ([2,1] : List (Fin 4)).get i)
  have b := second.rename_l (fun i => ([2,0] : List (Fin 4)).get i)
  have test := row.rename_l (fun i => ([3,1,0] : List (Fin 4)).get i)
  exact ((a.and_l Z lang b).and_l Z lang test).ex_l.ex_l

omit lang in
/-- 容器只需对基本运算封闭并含有界以下的序数与全部自然数。
两次代入仅在当前实参 u 处要求单值。 -/
theoremₛ Rj_fibers_d.table_l (hw : M.IsOmega ω) (ot : M.IsOrdinal θ)
    (lev : Rth_level_d k ω c X θ n E ρ) (row : Ru_row_d k ω c X θ E g)
    (ct : Rd_closed_d T) (wt : M.MemberSubset ω T)
    (fib : Rj_fibers_d D T X f (Rj_query_d k ω c X g Φ Ψ)) (uv : Rd_entry_d u v f)
    (ir : M.mem i ρ) (it : M.MemberSubset i T) (ix : M.mem i X) (yx : M.mem y X)
    (first : ∀ a, M.mem a X → (Φ u a ↔ a = i)) (second : ∀ b, M.mem b X → (Ψ u b ↔ b = y)) :
    Rth_at_d E i y v := by
  haveₛ⟨Q,_,hit⟩ := lev.unfold_l.2.1.2 _ ir _ yx
  have bounded := ((lev.entry_l Z hw ot).mp hit).2.2.2.bounded_l Z hw ct wt it
  have eq : v = Q := by
    refine Z.1.eq_of_same_members v Q fun z => (fib.read u v uv z).trans ?_
    constructor
    · rintro ⟨_,a,ax,b,bx,⟨ha,hb⟩,test⟩
      obtain rfl := (first a ax).mp ha
      obtain rfl := (second b bx).mp hb
      exact (row.read_l hit).mpr test
    exact fun zq => ⟨bounded _ zq,i,ix,y,yx,⟨(first i ix).mpr rfl,(second y yx).mpr rfl⟩,
      (row.read_l hit).mp zq⟩
  exact eq.symm ▸ hit

end YesMetaZFC.SetTheory.InnerModel
