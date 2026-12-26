import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionIntersection
import YesMetaZFC.SetTheory.Descriptive.Topology.Topology
open scoped YesMetaZFC.Tactic.Slim

/-! # 树的支撑扩充和二元并

更大的字母表不产生新分支。并树的每条分支必有一侧容纳其全部前缀，
因为同一分支上任意两个有限前缀可以比较。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable {ω Γ Λ Y Y' F F' T S U : M.Domain}

theoremₛ tc_widen_l (hw : M.IsOmega ω) (sub : M.MemberSubset Γ Λ)
    (pair : M.IsCartesianProduct I Y ω Γ) (pair' : M.IsCartesianProduct I Y' ω Λ)
    (space : Fseq_space_d I ω Y F) (space' : Fseq_space_d I ω Y' F') (tr : Tree_d F T) :
    Tree_d F' T ∧ ∀ x, Tp_projection_d I ω ω Y' F' T x ↔ Tp_projection_d I ω ω Y F T x := by
  have yy : M.MemberSubset Y Y' := by
    intro p hp
    obtain ⟨a,ha,b,hb,ab⟩ := (pair _).mp hp
    exact (pair' _).mpr ⟨a,ha,b,sub _ hb,ab⟩
  have ff : M.MemberSubset F F' := by
    intro t ht
    obtain ⟨n,hn,ft⟩ := (space _).mp ht
    exact (space' _).mpr ⟨n,hn,ft.mono_target_l I yy⟩
  have down {s t} (st : M.MemberSubset s t) (sf : M.mem s F') {n}
      (ft : M.IsSetFunctionFromTo I t n Y) : M.mem s F := by
    obtain ⟨m,mw,fs⟩ := (space' _).mp sf
    have fs₀ : Fn0_d m Y s := (fn0_of_function_l k fs).retarget_l (fun {i b} ib =>
      ft.output_mem_of_pairMember (ib.elim fun p h => ⟨p,h.1,st _ h.2⟩))
    exact (space _).mpr ⟨m,mw,fn0_function_l k fs₀⟩
  refine ⟨⟨fun t ht => ff _ (tr.1 _ ht),?_⟩,fun x => ⟨?_,?_⟩⟩
  · intro t ht s hs st
    obtain ⟨_,_,ft⟩ := (space _).mp (tr.1 _ ht)
    exact tr.2 _ ht _ (down st hs ft) st
  · rintro ⟨q,fq,br,proj⟩
    refine ⟨q,⟨fq.1,fq.2.1,?_⟩,fun t ht => br _ (ff _ ht),proj⟩
    intro i hi
    obtain ⟨n,ni,hn⟩ := hw.1.2 i hi
    obtain ⟨t,ft,cut,_⟩ := ds_prefix_l I Z hw fq hn
    have sub := (ds_restrict_iff_l I ft fq.1).mp cut
    have h := br t ((space' t).mpr ⟨n,hn,ft⟩) sub
    obtain ⟨_,_,ft'⟩ := (space t).mp (tr.1 _ h)
    obtain ⟨p,_,ip⟩ := ft.2.2 _ ni.predecessor_mem
    exact ⟨p,ft'.output_mem_of_pairMember ip,((cut.2 _ _).mp ip).2⟩
  · rintro ⟨q,fq,br,proj⟩
    exact ⟨q,fq.mono_target_l I yy,fun t ht tq => br _ (down tq ht fq) tq,proj⟩

theoremₛ tc_union_l (hw : M.IsOmega ω) (space : Fseq_space_d I ω Y F)
    (t : Tree_d F T) (s : Tree_d F S) (un : ∀ p, M.mem p U ↔ M.mem p T ∨ M.mem p S) :
    Tree_d F U ∧ ∀ x, Tp_projection_d I ω ω Y F U x ↔
      Tp_projection_d I ω ω Y F T x ∨ Tp_projection_d I ω ω Y F S x := by
  refine ⟨⟨fun p h => ((un p).mp h).elim (t.1 p) (s.1 p),?_⟩,fun x => ⟨?_,?_⟩⟩
  · intro p hp q hq qp
    exact (un _).mpr (((un _).mp hp).imp (fun h => t.2 _ h _ hq qp) (fun h => s.2 _ h _ hq qp))
  · rintro ⟨q,fq,br,proj⟩
    by_cases h : Branch_d F T q
    · exact .inl ⟨q,fq,h,proj⟩
    refine .inr ⟨q,fq,?_,proj⟩
    intro a af aq
    apply Classical.byContradiction
    intro no
    have at₀ := ((un _).mp (br _ af aq)).resolve_right no
    apply h
    intro b bf bq
    obtain ⟨n,hn,fa⟩ := (space a).mp af
    obtain ⟨m,hm,fb⟩ := (space b).mp bf
    rcases ds_prefix_compare_l I Z.1 (hw.isOrdinal k) hn hm fa fb fq.1 aq bq with ab | ba
    · exact ((un _).mp (br _ bf bq)).resolve_right (fun bs => no (s.2 _ bs _ af ab))
    · exact t.2 _ at₀ _ bf ba
  · rintro (⟨q,fq,br,proj⟩ | ⟨q,fq,br,proj⟩)
    · exact ⟨q,fq,fun p hp pq => (un _).mpr (.inl (br _ hp pq)),proj⟩
    · exact ⟨q,fq,fun p hp pq => (un _).mpr (.inr (br _ hp pq)),proj⟩

end YesMetaZFC.SetTheory.LargeCardinal
