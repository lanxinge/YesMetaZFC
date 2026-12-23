import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.CriticalInterleaving
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TwoCardinals
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.AcceptableTree

/-! # 保留两个旧基数时必有的生成元下界
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S j d i x b r A F p α β η χ μ L Q T : M.Domain}
variable {U W G N ξ ζ A' b' O : M.Domain}

set_predicate Itp_length_d / itp_length_m (R ξ L) in M :=
  ⟪∃ p d F, rd_entry0_sat_l(ξ,p,R) ∧ It_payload_d(p,d,L,F)⟫

/-- 操作行号逆序或重复，或者后供体给出压小旧行号的实际单射。 -/
set_predicate Itp_length_fault_d / itp_length_fault_m (O R) in M using (Extensional M) :=
  ⟪∃ ξ ζ L U b N S, ξ ∈ ζ ∧ Itp_length_d(R,ξ,L) ∧ Itp_length_d(R,ζ,U) ∧
    rd_entry0_sat_l(ζ,b,O) ∧ kpair0_sat_l(b,N,S) ∧
      (L ∉ U ∨ ∃ μ ∈ L, Ra_number_d(μ,N,L))⟫

def Itp_length_order_d (O R : M.Domain) : Prop :=
  ∀ ⦃ξ ζ L U b N S⦄, M.mem ξ ζ → Itp_length_d R ξ L → Itp_length_d R ζ U →
    Rd_entry_d ζ b O → KPair_d M b N S → M.mem L U ∧ Ra_card_d L N

variable (l : M.Models KP) in
/-- 直接从节点表核对行长是否仍为基数。 -/
set_predicate Itc_card_d / itc_card_m (O i L) in M using l,l.1 :=
  ⟪∀ b N S, rd_entry0_sat_l(i,b,O) → kpair0_sat_l(b,N,S) → Ra_card_d(L,N)⟫

/-- 仅记录实际行号没有严格递增的两条操作。 -/
set_predicate Itc_reversal_d / itc_reversal_m (R) in M :=
  ⟪∃ ξ ζ L W, ξ ∈ ζ ∧ Itp_length_d(R,ξ,L) ∧ Itp_length_d(R,ζ,W) ∧ L ∉ W⟫

theoremₛ Itp_use_d.length_l (use : Itp_use_d T R j i ξ d L F) : Itp_length_d R ξ L := by
  haveₛ⟨p,xp,pay⟩ := use.2.2
  exact ⟨p,d,F,xp,pay⟩

theoremₛ Itp_length_order_d.strict_l (Z : M.Models ZF) (tree : It_tree_d Z ω c α T O G R)
    (ordered : Itp_length_order_d O R) : ¬ Itc_reversal_d R := by
  rintro ⟨ξ,ζ,L,W,xz,old,new,no⟩
  haveₛ⟨p,_,_,zp,_⟩ := id new
  haveₛ⟨j,ja,sj⟩ := (tree.move_domain _).mp ⟨p,zp⟩
  haveₛ⟨b,zb⟩ := (tree.diagram.model_domain _).mp
    (tree.diagram.order.ordinal.transitive _ ja _ sj.predecessor_mem)
  haveₛ⟨N,S,code⟩ := tree.diagram.models _ _ zb
  exact no (ordered xz old new zb code.1).1

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models

theoremₛ It_tree_d.length_order_l :
    Itp_length_fault_d O R ∨ Itp_length_order_d O R := by
  refine Classical.or_iff_not_imp_left.mpr ?_
  intro no ξ ζ L U b N S xz old new zb key
  have good := fun bad => no ⟨ξ,ζ,L,U,b,N,S,xz,old,new,zb,key,bad⟩
  have lu : M.mem L U := Classical.byContradiction fun bad => good (.inl bad)
  haveₛ⟨p,d,F,zp,pay⟩ := new
  haveₛ⟨_,j,_,_,_,_,_,sj,step⟩ := tree.used_l CM models O zp pay
  haveₛ⟨_,_,_,_,_,_,_,_,sr,_,_,rb,m,own,_,_,loc,_⟩ := step.owner_l Z tree models
  have ja := (tree.diagram.order.bound _ _ (tree.diagram.map_bound_l Z step.map)).2
  obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1
    ((tree.diagram.order.ordinal.mem ja).mem sj.predecessor_mem) sj sr
  obtain rfl := tree.diagram.model_function.2 _ _ _ zb rb
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key m.1.1
  haveₛ⟨_,_,un,_,_⟩ := loc
  exact ⟨lu,own.transitive _ un _ lu,step.action.length.mem lu,
    fun μ ml num => good (.inr ⟨μ,ml,num⟩)⟩

variable (root : Smem_d I c X Q) (lim : M.IsLimitOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (acc : Ra_acceptable_d k A β)
include root lim lx acc

/-- 两个旧基数在这一行的供体中仍为基数，且先后落在行长以下，
则较小基数的每一点都已被命中。只用本站的基数判定。 -/
theoremₛ Itp_length_d.reach_l (three : Itp_length_d R r W)
    (lu : M.mem L U) (uw : M.mem U W) (one : Itc_card_d O r L) (two : Itc_card_d O r U) :
    ∀ x, M.mem x L → Itp_reach_d ω T O G R r x := by
  haveₛ⟨p,d,F,rp,pay⟩ := three
  haveₛ⟨_,j,_,_,_,_,_,sj,step⟩ := tree.used_l CM models O rp pay
  haveₛ⟨_,_,b,N,S,_,_,_,sr,_,_,rb,m,own,source,agree,loc,_⟩ := step.owner_l Z tree models
  have order := tree.diagram.order
  have ja := (order.bound _ _ (tree.diagram.map_bound_l Z step.map)).2
  have or' := (order.ordinal.mem ja).mem sj.predecessor_mem
  obtain rfl := Structure.SuccessorOf.predecessor_eq Z.1 or' sj sr
  have card := one b N S rb m.1.1
  have card' := two b N S rb m.1.1
  haveₛ⟨A',η,_,oe,level,good⟩ := tree.acceptable_l CM models root lim lx acc rb m
  haveₛ⟨χ,supp,_⟩ := step.action.support_l Z tree.omega
  haveₛ⟨_,_,_,fn,_⟩ := loc
  have sub := step.action.two_cards_l Z own source supp agree fn oe level good card card' lu
    (step.action.length.transitive _ uw)
  intro x xl
  have xc := sub _ xl
  exact (step.reach_iff_l Z tree sj rb m supp x).mpr ⟨supp.sub _ xc,.inr xc⟩

variable (ordered : Itp_length_order_d O R)
include ordered

/-- 经过两枚更晚的行以后，最早行号以下的每个点已落在新行的真实生成支撑内。
只在第三行的供体中比较两个旧基数。 -/
theoremₛ Itp_length_order_d.two_l (xz : M.mem ξ ζ) (zr : M.mem ζ r)
    (one : Itp_length_d R ξ L) (two : Itp_length_d R ζ U) (three : Itp_length_d R r W) :
    ∀ x, M.mem x L → Itp_reach_d ω T O G R r x := by
  haveₛ⟨p,_,_,rp,_⟩ := id three
  haveₛ⟨j,ja,sj⟩ := (tree.move_domain _).mp ⟨p,rp⟩
  have oa := tree.diagram.order.ordinal
  have ra := oa.transitive _ ja _ sj.predecessor_mem
  haveₛ⟨b,rb⟩ := (tree.diagram.model_domain _).mp ra
  haveₛ⟨_,_,m,_⟩ := models _ _ rb
  haveₛ⟨b',zb⟩ := (tree.diagram.model_domain _).mp (oa.transitive _ ra _ zr)
  haveₛ⟨_,_,code,_⟩ := models _ _ zb
  exact three.reach_l CM tree models root lim lx acc (ordered xz one two zb code.1.1).1
    (ordered zr two three rb m.1.1).1
    (fun _ _ _ h p => (ordered ((oa.mem ra).transitive _ zr _ xz) one three h p).2)
    (fun _ _ _ h p => (ordered zr two three h p).2)

end YesMetaZFC.SetTheory.LargeCardinal
