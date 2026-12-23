import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.Appearance

/-! # 被动序列中一行的读取条件
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X d P i x b A t h H F q p χ B L K : M.Domain}

variable (l : M.Models KP) in
/-- 测试行的上界 b 是临界点在本层的后继。没有更高内部基数时取层高。 -/
set_predicate Eg_test_bound_d / eg_test_bound_m (d L X b) in M using l,l.1 :=
  ⟪d ∈ b ∧ b ⊆ L ∧ Ra_local_size_d(d,b,X) ∧
    (Formula.satisfies_extensionalEq_iff_eq(b,L) ∨ Ra_card_d(b,X))⟫

variable (l : M.Models KP) in
/-- 在给定的被动谓词 P 中读一整行。活动结构的标号 1 部分和
以 L 为第一坐标的记录逐个吻合。测度、支撑界与索引图取自同一份数据。 -/
set_predicate Eg_record_d / eg_record_m (ω P L d F X) in M using l,l.1 :=
  ⟪∃ A χ b H, Eg_row_at_d(ω,P,d,L,F,X,A,χ) ∧ Eg_test_bound_d(d,L,X,b) ∧
    Eg_active_d(ω,A,X,d,b,χ,L,F,H) ∧
    ∀ t ∈ X, rd_entry0_sat_l(L,t,P) ↔ ∃ q ∈ H, ra_tag_sat_l[1] (X,q,t)⟫

variable (l : M.Models KP) in
/-- 一条谓词元素能被同一行号上的完整主动行解释。 -/
set_predicate Eg_recorded_d / eg_recorded_m (ω P p) in M using l,l.1 :=
  ⟪∃ L t X d F, kpair0_sat_l(p,L,t) ∧ t ∈ X ∧ Eg_record_d(ω,P,L,d,F,X)⟫

variable (l : M.Models KP) in
/-- 逐条要求谓词中的记录有对应的活动行。这是序列编码条件，
并不要求各行的扩张子本身都存放在被动层内。 -/
set_predicate Eg_sequence_d / eg_sequence_m (ω P) in M using l,l.1 :=
  ⟪∀ p ∈ P, Eg_recorded_d(ω,P,p)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ Eg_record_d.level_l (row : Eg_record_d k ω P L d F X) :
    M.IsOrdinal L ∧ InnerModel.Ja_value_d P L X ∧ Ra_height_d L X ∧ Eg_row_d k ω P d L F := by
  haveₛ⟨A,χ,_,_,data,_⟩ := row
  haveₛ⟨_,_,_,_,_,idx,ht,same,_⟩ := id data
  haveₛ⟨_,lx,_,_,_,_,_,card,_⟩ := idx
  exact ⟨card.2.1,ja_value_congr_l K card.2.1 lx (B := P) (fun _ h => (same _ h).symm),
    ra_height_part_iff_l.mp ht,X,A,χ,data⟩

theoremₛ eg_test_bound_l (ol : M.IsOrdinal L) (lx : InnerModel.Ja_value_d A L X)
    (ht : Ra_height_d L X) (dl : M.mem d L) : ∃ b, Eg_test_bound_d d L X b := by
  by_cases small : Ra_local_size_d d L X
  · exact ⟨L,dl,(fun _ h => h),small,.inl rfl⟩
  obtain ⟨i,no⟩ := Classical.not_forall.mp small
  obtain ⟨il,large⟩ := Classical.not_imp.mp no
  haveₛ⟨b,db,sub,card,num⟩ := ja_internal_next_l Z ol lx (ol.mem dl) ((ht _).mp dl).1
    (ol.mem il) ((ht _).mp il).1 large
  exact ⟨b,db,(fun x h => ol.transitive _ il _ (sub _ h)),num,.inr card⟩

end YesMetaZFC.SetTheory.LargeCardinal
