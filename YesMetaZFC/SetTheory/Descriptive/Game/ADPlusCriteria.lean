import YesMetaZFC.SetTheory.Descriptive.Game.ADPlus
open scoped YesMetaZFC.Tactic.Slim

/-! # AD⁺ 闭句与按实际对象给出的三项条件等价

树码给出所有子边上的序数秩和逐个输入的真值集。策略只需在本方
负责的有限历史上有定义。获胜条件直接读取连续函数在该对局的值。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ adp_at_l {ω B S V} (base : Adp_base_d I ω S B V) :
    M.SatisfiesSentence Axioms.ad_plus ↔ Dcr_d I ω B ∧ ∀ X, M.MemberSubset X B → Adp_set_d I ω S B V X := by
  refine (ad_plus_axiom_sat_l I Z.1).trans ⟨?_,fun h => ⟨ω,S,B,V,base,h⟩⟩
  rintro ⟨w,F,D,J',b,dc,all⟩
  have ew := b.1.1.eq_l Z.1 base.1.1
  subst w
  have eb := baire_unique_l I Z.1 b.1 base.1
  have es := Z.1.eq_of_same_members F S fun s => (b.2.1 s).trans (base.2.1 s).symm
  have ev := Z.1.eq_of_same_members J' V fun i => (b.2.2 i).trans (base.2.2 i).symm
  subst F D J'
  exact ⟨dc,all⟩

/-- 取消打包后的实际树、秩和根求值。 -/
theoremₛ ib_ranked_iff_l {ω S B X} (sub : M.MemberSubset X B) :
    Ib_d I ω S B X ↔
    ∃ ξ D T R N F H o, M.IsOrdinal ξ ∧ Fseq_space_d I ω ξ D ∧ Btree_d I ω D S T R N F ∧
      Wr_d I T R H ∧ (∀ a, ¬ M.mem a o) ∧ M.mem o T ∧
      ∀ x, M.mem x B → ∃ V, Bsem_d I T R N F x V ∧ (M.mem o V ↔ M.mem x X) ∧
        ∀ W, Bsem_d I T R N F x W → W = V := by
  constructor
  · intro h
    obtain ⟨ξ,D,c,H,T,R,N,F,o,ord,fin,rank,pack,tree,empty,read⟩ := h.rank_eval_l I Z
    obtain ⟨T',R',N',F',pack',_,wr⟩ := rank
    obtain ⟨t,r,n,f⟩ := bpack_unique_l I pack' pack
    subst T' R' N' F'
    obtain ⟨e,he,et⟩ := tree.root
    exact ⟨ξ,D,T,R,N,F,H,o,ord,fin,tree,wr,empty,
      Z.1.eq_of_same_members e o (fun a => iff_of_false (he a) (empty a)) ▸ et,read⟩
  · rintro ⟨ξ,D,T,R,N,F,H,o,ord,fin,tree,_,empty,_,read⟩
    obtain ⟨c,pack⟩ := bpack_exists_l I T R N F
    refine ⟨ξ,D,c,ord,fin,⟨T,R,N,F,pack,tree⟩,fun x => ?_⟩
    by_cases hx : M.mem x B
    · obtain ⟨V,sem,root,_⟩ := read x hx
      exact root.symm.trans ((bsat_root_l I Z pack tree sem empty).symm.trans (and_iff_right hx).symm)
    · exact iff_of_false (fun h => hx (sub x h)) (fun h => hx h.1)

/-- 显式列出小于 Θ 的每一项序数游戏，消去另存的收益集合和时序表。 -/
theoremₛ ao_winning_iff_l {ω S B J X} (base : Adp_base_d I ω S B J) :
    Ao_det_d I ω S B J X ↔
    ∀ γ, M.IsOrdinal γ → (∃ a, M.mem a γ) → (∃ p, Ao_onto_d I B γ p) →
      ∀ F D f, Fseq_space_d I ω γ F → M.IsFunctionSpace I D ω γ → Ao_cont_d I F S D B f →
      ∃ b σ, Gm_strategy_d I b ω γ F σ ∧ ∀ x y, Rd_entry_d x y f → Gm_follows_d I b ω σ x →
        (if b then M.mem y X else ¬ M.mem y X) := by
  have val {D f W} (fn : M.IsSetFunctionFromTo I f D B) (pre : Ip_d I D f X W)
      {x y} (xy : Rd_entry_d x y f) : M.mem x W ↔ M.mem y X :=
    (pre x).trans ⟨fun ⟨_,v,xv,hv⟩ => fn.1.2 x v y xv xy ▸ hv,
      fun h => ⟨fn.input_mem_of_pairMember xy,y,xy,h⟩⟩
  constructor
  · rintro det γ ord ⟨a,ha⟩ ⟨p,onto⟩ F D f fin runs cont
    obtain ⟨W,pre⟩ := ip_exists_l I Z D f X
    obtain ⟨b,σ,str,win⟩ := (ao_strategy_iff_l Z base.1.1 ha fin runs base.2.2).mp
      (det γ p F D f W ⟨ord,⟨a,ha⟩,onto,fin,runs,cont,pre⟩)
    refine ⟨b,σ,str,fun x y xy follow => ?_⟩
    have hx := win x (cont.1.input_mem_of_pairMember xy) follow
    rwa [val cont.1 pre xy] at hx
  · rintro all γ p F D f W ⟨ord,⟨a,ha⟩,onto,fin,runs,cont,pre⟩
    obtain ⟨b,σ,str,win⟩ := all γ ord ⟨a,ha⟩ ⟨p,onto⟩ F D f fin runs cont
    apply (ao_strategy_iff_l Z base.1.1 ha fin runs base.2.2).mpr
    refine ⟨b,σ,str,fun x hx follow => ?_⟩
    obtain ⟨y,_,xy⟩ := cont.1.2.2 x hx
    rw [val cont.1 pre xy]
    exact win _ _ xy follow

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 对任意给定的内部自然数、实数和整数有限串空间，逐项展开 AD⁺。 -/
theoremₛ ad_plus_iff_l {ω B S} (base : Baire_d I ω B) (space : Fseq_space_d I ω ω S) :
    M.SatisfiesSentence Axioms.ad_plus ↔
      (∀ D R a, M.MemberSubset D B → M.mem a D →
        (∀ x, M.mem x D → ∃ y, M.mem y D ∧ Rd_entry_d x y R) → ∃ g, Dc_chain_d I ω D R a g) ∧
      ∀ X, M.MemberSubset X B →
      (∃ ξ D T R N F H o, M.IsOrdinal ξ ∧ Fseq_space_d I ω ξ D ∧ Btree_d I ω D S T R N F ∧
        Wr_d I T R H ∧ (∀ a, ¬ M.mem a o) ∧ M.mem o T ∧
        ∀ x, M.mem x B → ∃ V, Bsem_d I T R N F x V ∧ (M.mem o V ↔ M.mem x X) ∧
          ∀ W, Bsem_d I T R N F x W → W = V) ∧
      ∀ γ, M.IsOrdinal γ → (∃ a, M.mem a γ) → (∃ p, Ao_onto_d I B γ p) →
        ∀ F D f, Fseq_space_d I ω γ F → M.IsFunctionSpace I D ω γ → Ao_cont_d I F S D B f →
        ∃ b σ, Gm_strategy_d I b ω γ F σ ∧ ∀ x y, Rd_entry_d x y f → Gm_follows_d I b ω σ x →
          (if b then M.mem y X else ¬ M.mem y X) := by
  obtainₛ J,turns := ⟪n ∈ ω | Gm_even_d(ω,n)⟫ using I
  have full : Adp_base_d I ω S B J := ⟨base,space,turns⟩
  exact (adp_at_l Z full).trans (and_congr_right fun _ => forall_congr' fun _ =>
    imp_congr_right fun sub => and_congr (ib_ranked_iff_l Z sub) (ao_winning_iff_l Z full))

end YesMetaZFC.SetTheory
