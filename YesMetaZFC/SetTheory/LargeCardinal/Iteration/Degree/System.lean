import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptMember
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterImage

/-! # 带谓词直极限上的次数计算
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {X Y c e R S j f g P i x y a b A t h H u B U G : M.Domain}
variable {K C l : M.Domain}

/-- 从极限投影族 H 读出第 i 站的载体和谓词。
P 沿用节点标记，故这一定义也适用于取尾段后的投影族。 -/
set_predicate Ild_leg_d / ild_leg_m (H P i X A f) in M :=
  ⟪rd_entry0_sat_l(i,f,H) ∧ (∀ x, x ∈ X ↔ ∃ y, rd_entry0_sat_l(x,y,f)) ∧
    ∀ x, x ∈ A ↔ x ∈ X ∧ rd_entry0_sat_l(i,x,P)⟫

/-- 带谓词的直极限。图族 G、投影族 H 和各站谓词 P 都是内部集合。
只使用一级初等性与共同后站，不在此假设更高行的整表传递。 -/
structure Ild_limit_d (l : M.Models KP) (G H P Y B : M.Domain) : Prop where
  level : Ra_level_d B Y
  leg : ∀ ⦃i X A f⦄, Ild_leg_d H P i X A f →
    Ra_level_d A X ∧ Spred_s1_emb_d (kp_pair_l l) X A Y B f
  link : ∀ ⦃i X A f t U C g j⦄, Ild_leg_d H P i X A f → Ild_leg_d H P t U C g →
    It_map_d G i t j → Spred_s1_emb_d (kp_pair_l l) X A U C j ∧ Cp0_d X U Y j g f
  later : ∀ ⦃i X A f⦄, Ild_leg_d H P i X A f → ∀ y, M.mem y Y →
    ∃ t U C g j u, Ild_leg_d H P t U C g ∧ It_map_d G i t j ∧ Rd_entry_d u y g

theoremₛ Ild_leg_d.unique_l (e : Extensional M) (left : Ild_leg_d H P i X A f)
    (right : Ild_leg_d H P i U C f) : X = U ∧ A = C := by
  obtain rfl := e.eq_of_same_members X U fun x => (left.2.1 x).trans (right.2.1 x).symm
  exact ⟨rfl,e.eq_of_same_members _ _ fun x => (left.2.2 x).trans (right.2.2 x).symm⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (sys : Ild_limit_d k G H P Y B)
include Z sys

theoremₛ Ild_limit_d.elementary_l (leg : Ild_leg_d H P i X A f)
    (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S) :
    Spred_s1map_d I c R e S f sx.1 sy.1 := by
  haveₛ⟨_,_,_,_,_,a,b,h⟩ := sys.leg leg
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 sx a
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 sy b
  exact h

/-- 将一个已知投影值沿任一后站的交换方块重读。 -/
theoremₛ Ild_limit_d.commutes_l (src : Ild_leg_d H P i X A f)
    (dst : Ild_leg_d H P t U C g) (edge : It_map_d G i t j)
    (xu : Rd_entry_d x u j) (xy : Rd_entry_d x y f) : Rd_entry_d u y g := by
  haveₛ⟨⟨_,_,_,_,_,_,step⟩,comp⟩ := sys.link src dst edge
  haveₛ⟨_,_,_,_,_,_,_,leg⟩ := sys.leg dst
  exact (comp.value_l (fn0_of_function_l k step.inject.1) (fn0_of_function_l k leg.inject.1) xu).mp xy

end YesMetaZFC.SetTheory.LargeCardinal
