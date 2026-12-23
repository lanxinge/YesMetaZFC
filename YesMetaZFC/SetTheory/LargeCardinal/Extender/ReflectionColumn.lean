import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionTest
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionTower
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteSpace

/-! # 原截面反射目标中的固定坐标
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c d P i a δ A n t H D μ E B C s θ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

include Z in
/-- 对任意内部有限的元数，含 d 的后继层已包含全部 d 值列。在其上分离一个柱集。 -/
theoremₛ Ek_tower_d.column_l (tower : Ek_tower_d ω δ C)
    (dc : M.mem d C) (wd : M.mem ω d)
    (nw : M.mem n ω) (hi : M.mem i n) (ad : M.mem a d) :
    ∃ B, Ek_test_d ω d C B ∧ ∀ s, M.mem s B ↔ Fn0_d n d s ∧ Rd_entry_d i a s := by
  haveₛ⟨_,θ,H,level,dh⟩ := tower.cover _ dc
  have tr := level.transitive
  have nh := tr _ (tr _ dh _ wd) _ nw
  have ih := tr _ nh _ hi
  have ah := tr _ dh _ ad
  haveₛ⟨_,_,U,high,hu⟩ := tower.cover _ level.mem
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ set! (s n d i a) ⟪⌜fn0_m⌝ₚ(n,d,s) ∧ ⌜rd_entry0_m⌝ₚ(i,a,s)⟫
    delta0 := deltaₛ .conj (fn0_delta_l ..) (rd_entry0_delta_l ..) }
  let ρ := envₛ[n,d,i,a]
  haveₛ⟨B,bc,read⟩ := rd_separation_l k (tower.closed_l k) tower.transitive high.mem high.transitive
    φ ρ (by rowₛ [high.transitive _ hu _ nh,high.transitive _ hu _ dh,
      high.transitive _ hu _ ih,high.transitive _ hu _ ah]) hu
  have eq s : M.mem s B ↔ Fn0_d n d s ∧ Rd_entry_d i a s := by
    have sat : φ.toUnarySchema.denote ρ s ↔ Fn0_d n d s ∧ Rd_entry_d i a s := by
      simp only [φ,schema_eval,Formula.satisfies_conj_iff,fn0_sat_l Z.1,rd_entry0_sat_l Z.1]
      rfl
    rw [read,sat]
    exact and_iff_right_of_imp fun h => rd_finite_seq_mem_l Z tower.omega level.closed dh nw
      (fn0_function_l k (h.1.mono_target_l (tr _ dh)))
  exact ⟨B,⟨bc,fun s sb => ⟨n,nw,((eq _).mp sb).1⟩⟩,eq⟩

/-- 两项测试的像有公共点，则原测试也相交。只用交及相对补。 -/
theoremₛ Ek_boolean_d.meet_l (bool : Ek_boolean_d ω d μ E) (xy : Rd_entry_d X Y E) (ab : Rd_entry_d A B E)
    (ty : M.mem t Y) (tb : M.mem t B) : ∃ s, M.mem s X ∧ M.mem s A := by
  apply Classical.byContradiction
  intro none
  have cut : Rd_fun_d .diff X A X X := fun s =>
    ⟨fun sx => ⟨sx,fun sa => none ⟨s,sx,sa⟩⟩,And.left⟩
  exact (((bool.2 _ _ _ _ _ _ xy ab xy).2 cut t).mp ty).2 tb

include Z in
/-- 目标截面有一列在第 i 个位置取 c < d，原截面已有这样的列。
参数允许同时含有其他元数，柱集只选择当前的 n 元部分。 -/
theoremₛ Ek_reflect_d.column_l (tower : Ek_tower_d ω δ C)
    (refl' : Ek_reflect_d ω A d μ C C E) (card : Ra_card_d d C)
    (wd : M.mem ω d) (nw : M.mem n ω) (hi : M.mem i n) (ad : M.mem a d)
    (ft : Fn0_d n μ t) (it : Rd_entry_d i a t) (ta : M.mem t A) :
    ∃ s, Fn0_d n d s ∧ Rd_entry_d i a s ∧ M.mem s A := by
  haveₛ⟨_,_,table,_,bool,_,_,_,_,const,_,⟨X,Y,xy,left,right⟩,_⟩ := refl'
  haveₛ⟨B,test,col⟩ := tower.column_l Z card.1 wd nw hi ad
  haveₛ⟨D,bd⟩ := table.total_l test
  have td := (const _ nw _ hi _ ad _ _ bd (fun s fs => (col s).trans (and_iff_right fs)) t ft).mpr it
  have ty := (right t).mpr ⟨⟨n,nw,ft⟩,ta⟩
  haveₛ⟨s,sx,sb⟩ := bool.meet_l xy bd ty td
  haveₛ⟨fs,is'⟩ := (col s).mp sb
  exact ⟨s,fs,is',((left s).mp sx).2⟩

end YesMetaZFC.SetTheory.LargeCardinal
