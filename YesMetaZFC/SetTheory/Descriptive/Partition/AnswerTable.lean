import YesMetaZFC.SetTheory.Descriptive.Partition.Labels
open scoped YesMetaZFC.Tactic.Slim

/-! # 同时消去一张应答表对截面标号的依赖

局面 s 的标号只在自己的截面有定义，其长度无需预先固定。
对局面、着法对 (s,a) 的每一位，都可以用同一无界集上的任意保序标号。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

set_predicate Ko_answer_d / ko_answer_m (Q s l a) in M :=
  ⟪∃ p, KPair_d(p,s,l) ∧ Rd_entry_d(p,a,Q)⟫

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Ko_bit_d / ko_bit_m (S C Y H R δ p Q i f) in M using J :=
  ⟪∃ s ∈ S, ∃ a ∈ C, ∃ t l, KPair_d(t,s,a) ∧ Rd_entry_d(t,i,p) ∧
    Ko_read_d(Y,H,R,δ,s,f,l) ∧ Ko_answer_d(Q,s,l,a)⟫

noncomputable defₛ Ko_table_d (S C Y H R δ : M.Domain) : Prop :=
  ∀ Q, ∃ A, M.MemberSubset A δ ∧ Oc_unbounded_d δ A ∧
    ∀ s X, M.mem s S → Ks_slice_d Y H s X → ∀ l r, Ko_label_d X R A l → Ko_label_d X R A r →
    ∀ a, M.mem a C → (Ko_answer_d Q s l a ↔ Ko_answer_d Q s r a)

variable {ω B κ S C Y H R δ τ : M.Domain} (cap : Ao_bound_d I ω B κ)
    (ss : M.CardinalLessOrEqual I S κ) (sc : M.CardinalLessOrEqual I C κ)
    (sy : M.CardinalLessOrEqual I Y κ) (total : Ko_total_d Y R)
include cap ss sc total

theoremₛ ko_table_l (bound : Ks_bound_d I S Y H R τ) (ot : M.IsOrdinal τ)
    (size : M.CardinalLessOrEqual I τ κ) (short : Kp_bound_d I κ δ) (uni : Kb_uniform_d τ δ κ) :
    Ko_table_d S C Y H R δ := by
  intro Q
  letₛ W := ⟪S × C⟫ using I
  obtain ⟨p,inj⟩ := cap.product_l Z ss sc hW
  letₛ U := ⟪τ ⟶ δ⟫ using I
  letₛ V := ⟪κ ∪ U⟫
  obtainₛ P,rel,read := ⟪i, f ∈ V | Ko_bit_d(S,C,Y,H,R,δ,p,Q,i,f)⟫ using I
  obtain ⟨A,sub,un,fixed⟩ := uni P
  refine ⟨A,sub,un,?_⟩
  intro s X hs slice l r hl hr a ha
  obtain ⟨t,sa⟩ := I.total s a
  obtain ⟨i,hi,ti⟩ := inj.1.2.2 t ((hW t).mpr ⟨s,hs,a,ha,sa⟩)
  have bit f b (inc : Kp_inc_d τ A f) (data : Ko_read_d I Y H R δ s f b) :
      Rd_entry_d i f P ↔ Ko_answer_d Q s b a := by
    apply (read i f).trans
    constructor
    · rintro ⟨_,_,s',_,a',_,t',b',pair,t'i,c,h⟩
      obtain rfl := inj.2 t t' i ti t'i
      obtain ⟨rfl,rfl⟩ := I.injective sa pair
      exact c.unique_l Z inc.1 data ▸ h
    · intro h
      exact ⟨(hV i).mpr (Or.inl hi),(hV f).mpr (Or.inr ((hU f).mpr
        (fn0_function_l k (inc.1.mono_target_l sub)))),s,hs,a,ha,t,b,sa,ti,data,h⟩
  obtain ⟨f,hf,u⟩ := ko_read_l Z short sub un ot size total bound hs slice hl
  obtain ⟨g,hg,v⟩ := ko_read_l Z short sub un ot size total bound hs slice hr
  exact (bit f l hf u).symm.trans ((fixed f g hf hg i hi).trans (bit g r hg v))

include sy in
theoremₛ ko_space_l (ad : AD_d I) (H : M.Domain) :
    ∃ δ, Kp_bound_d I κ δ ∧ Ko_table_d S C Y H R δ := by
  obtain ⟨α,oa,small,old⟩ := ks_sections_l Z cap ss sy H R
  have ok := cap.card.1.1
  have self : M.CardinalLessOrEqual I κ κ := ZF.exists_inclusionInjection Z I (fun _ h => h)
  have choose τ (ot : M.IsOrdinal τ) (at' : M.MemberSubset α τ) (size : M.CardinalLessOrEqual I τ κ)
      (large : M.CardinalLessOrEqual I κ τ) : ∃ δ, Kp_bound_d I κ δ ∧ Ko_table_d S C Y H R δ := by
    have bound : Ks_bound_d I S Y H R τ := by
      intro s X hs slice wf
      obtain ⟨β,g,ob,ba,h⟩ := old s X hs slice wf
      exact ⟨β,g,ob,fun i hi => at' i (ba i hi),h⟩
    obtain ⟨δ,short,uni⟩ := kp_uniform_l Z cap ad ot size large
    exact ⟨δ,short,ko_table_l Z cap ss sc total bound ot size short uni⟩
  rcases KP.ordinal_trichotomy_l k oa ok with eq | ak | ka
  · exact choose κ ok (eq ▸ fun _ h => h) self self
  · exact choose κ ok (ok.transitive _ ak) self self
  · exact choose α oa (fun _ h => h) small (ZF.exists_inclusionInjection Z I (oa.transitive _ ka))

end YesMetaZFC.SetTheory.Descriptive
