import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateApproachFactor
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCountableTrace

/-! # 选定较早的壳，同时捕获参数与共尾列

只要 j 的共尾度不可数，给定任一可数批参数及一个在背景中可数共尾
的序数 b，就能在指定的共尾下标集上找到一个更早阶段。该站到 j 的
因子图命中这批参数，并在 b 的原像处连续。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel Ideal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ θ X A B T D K R i P H L F : M.Domain}
variable {N U W E S G C' χ κ ν π σ τ η j α β γ a b c d e f g p q r s x y z : M.Domain}
variable {A' B' C₀ D' H' N' R' P' S' T' U' V V' W' X' Y Y' Z' : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (seq : M.IsSequenceOfLength I R μ)
    (right : Lr_stage_d k ω μ W B R j H' N' D' π)
    (jm : M.mem j μ) (unc : ¬ M.IsCofinality I ω j) (acc : Oc_acc_d S j)
include hw seq right jm unc acc

theoremₛ Lr_stage_d.capture_l (sub : M.MemberSubset A N') (size : M.CardinalLessOrEqual I A ω) :
    ∃ i, M.mem i j ∧ M.mem i S ∧ ∀ H, Lr_prefix_d R i H →
      ∀ x, M.mem x A → ∃ y, Rd_entry_d x y π ∧ M.mem y H := by
  have bij := right.2.1.2.1
  obtainₛ f,res := ⟪π ↾ A⟫ using I
  have fn := res.isSetFunctionFromTo bij.1 sub
  obtainₛ U,ran := ⟪ranₛ(f)⟫ via fn
  have low : M.MemberSubset U H' := fun x h => ((ran x).mp h).elim fun _ a =>
    fn.output_mem_of_pairMember a
  have small := ZF.range_size_l I Z (hw.isOrdinal k) size fn ran
  obtainₛ T,cut := ⟪R ↾ j⟫ using I
  have lim := acc.limit_l right.2.2.2.ordinal
  obtain_dep ⟨v,vj,bound⟩ := fc_countable_prefix_l I Z hw lim unc (seq.restriction jm cut)
    (right.1.seen_l k cut) low small
  obtain_dep ⟨i,ij,vi,is'⟩ := acc.2 v vj
  refine ⟨i,ij,is',?_⟩
  intro H part x xa
  obtain_dep ⟨y,_,xy⟩ := fn.2.2 x xa
  obtain_dep ⟨r,rv,P,rp,yp⟩ := bound y ((ran y).mpr ⟨x,xy⟩)
  exact ⟨y,((res.2 x y).mp xy).2,(part y).mpr
    ⟨r,(lim.1.mem ij).transitive v vi _ rv,P,((cut.2 r P).mp rp).2,yp⟩⟩

theoremₛ Lr_stage_d.continuous_factor_l (sub : M.MemberSubset A N') (size : M.CardinalLessOrEqual I A ω)
    (bn : M.mem b N') (cf : M.IsCofinality I ω b) :
    ∃ i, M.mem i j ∧ M.mem i S ∧ ∀ H N D σ, Lr_stage_d k ω μ W B R i H N D σ →
      ∃ τ a, Spred_emb_d I ω N D N' D' τ ∧ Wd_crit_d I N τ i j ∧
        (∀ x y, Rd_entry_d x y τ ↔ ∃ z, Rd_entry_d x z σ ∧ Rd_entry_d y z π) ∧
        (∀ x, M.mem x A → ∃ y, Rd_entry_d y x τ) ∧ Rd_entry_d a b τ ∧ Ra_image_union_d τ a b := by
  obtain_dep ⟨P,⟨lb,pb,un⟩,pw⟩ := (ZF.cf_omega_countable_l I Z hw).mp cf
  obtainₛ U,add := ⟪A ∪ P⟫
  obtainₛ X,ins := ⟪U ∪ {b}⟫
  have tn := right.2.1.1
  have us : M.MemberSubset U N' := fun x h => ((add x).mp h).elim (sub x) (fun t => tn b bn x (pb x t))
  have xs : M.MemberSubset X N' := fun x h => ((ins x).mp h).elim (us x) (fun e => e.symm ▸ bn)
  have inf : M.IsInfiniteCardinal I ω ω :=
    ⟨ZF.omega_cardinal_l I Z hw,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
  have low := ZF.infinite_insert_l I Z hw inf (ZF.countable_union_two_l I Z hw size pw add) ins
  obtain_dep ⟨i,ij,is',cover⟩ := right.capture_l Z hw seq jm unc acc xs low
  refine ⟨i,ij,is',?_⟩
  intro H N D σ left
  obtain_dep ⟨τ,emb,crit,law⟩ := left.factor_l Z right ij
  have hit x (xx : M.mem x X) : ∃ y, Rd_entry_d y x τ := by
    obtain_dep ⟨z,xz,zh⟩ := cover H left.1 x xx
    obtain_dep ⟨y,_,yz⟩ := left.2.1.2.2.1 z zh
    exact ⟨y,(law y x).mpr ⟨z,yz,xz⟩⟩
  obtain_dep ⟨a,ab⟩ := hit b ((ins b).mpr (.inr rfl))
  have map := (spred_s1_of_emb_l I Z hw emb).bounded_l k left.2.1.1 tn
  refine ⟨τ,a,emb,crit,law,fun x xa => hit x ((ins x).mpr (.inl ((add x).mpr (.inl xa)))),
    ab,map.continuous_l Z ab lb.1 ?_⟩
  intro x xb
  obtain_dep ⟨y,yp,xy⟩ := (un x).mp xb
  obtain_dep ⟨z,zy⟩ := hit y ((ins y).mpr (.inl ((add y).mpr (.inr yp))))
  exact ⟨z,y,zy,pb _ yp,xy⟩

end YesMetaZFC.SetTheory
