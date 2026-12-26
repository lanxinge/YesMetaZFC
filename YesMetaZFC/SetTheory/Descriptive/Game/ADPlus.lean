import YesMetaZFC.Model.SetTheory.ProjectConnectives
import YesMetaZFC.SetTheory.Descriptive.Game.RealDependentChoice
import YesMetaZFC.SetTheory.Descriptive.Game.EvenSchedule
import YesMetaZFC.SetTheory.Descriptive.Borel.RankRelative
open scoped YesMetaZFC.Tactic.Slim

/-! # AD⁺ 的纯集合论闭句

地址空间取任意序数的有限串，叶标签仍是自然数的有限串。沿用原来
的良基布尔树和根值解释。小于 Θ 的非零序数直接以实数满射表达。
序数步博弈使用固定奇偶时序和所有内部对局，连续性以柱邻域定义。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)

/-- S 是自然数有限串空间。D 是序数 ξ 上的有限串空间。 -/
set_predicate Ib_d / ib_m (ω S B X) in M using I :=
  ⟪∃ ξ D c, Formula.satisfies_isOrdinal_iff(ξ) ∧ Fseq_space_d(ω,ξ,D) ∧
    Bcode_d(ω,D,S,c) ∧ Bden_d(ω,D,S,B,c,X)⟫

/-- 序数满射不要求存在反向选择函数。 -/
set_predicate Ao_onto_d / ao_onto_m (B γ p) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(p,B,γ) ∧
    (∀ α ∈ γ, ∃ x ∈ B, Formula.satisfies_orderedPairMem_iff(x,α,p))⟫

/-- 从对局空间 D 到 Baire 空间 B 的连续函数，F、S 分别为两边的有限历史。 -/
set_predicate Ao_cont_d / ao_cont_m (F S D B f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,D,B) ∧
    (∀ x y s, Formula.satisfies_orderedPairMem_iff(x,y,f) → s ∈ S → s ⊆ y →
      ∃ t ∈ F, t ⊆ x ∧ Cov_d(f,s,t))⟫

set_predicate Ao_game_d / ao_game_m (ω S B X γ p F D f W) in M using I :=
  ⟪Formula.satisfies_isOrdinal_iff(γ) ∧ (∃ a, a ∈ γ) ∧ Ao_onto_d(B,γ,p) ∧
    Fseq_space_d(ω,γ,F) ∧ Formula.satisfies_isFunctionSpace_iff(D,ω,γ) ∧
    Ao_cont_d(F,S,D,B,f) ∧ Ip_d(D,f,X,W)⟫

set_predicate Ao_det_d / ao_det_m (ω S B J X) in M using I :=
  ⟪∀ γ p F D f W, Ao_game_d(ω,S,B,X,γ,p,F,D,f,W) → Cg_det_d(ω,γ,F,J,D,W)⟫

set_predicate Adp_set_d / adp_set_m (ω S B J X) in M using I :=
  ⟪Ib_d(ω,S,B,X) ∧ Ao_det_d(ω,S,B,J,X)⟫

set_predicate Adp_base_d / adp_base_m (ω S B J) in M using I :=
  ⟪Baire_d(ω,B) ∧ Fseq_space_d(ω,ω,S) ∧ (∀ n, n ∈ J ↔ n ∈ ω ∧ Gm_even_d(ω,n))⟫

set_predicate Adp_d / adp_m () bound in M using I :=
  ⟪∃ ω S B J, Adp_base_d(ω,S,B,J) ∧ Dcr_d(ω,B) ∧
    (∀ X, X ⊆ B → Adp_set_d(ω,S,B,J,X))⟫

/-- 良基码的内部序数秩和逐个输入的唯一真值表。 -/
theoremₛ Ib_d.rank_eval_l (hZF : M.Models ZF) {ω S B X} (code : Ib_d I ω S B X) :
    ∃ ξ D c H T R N F z, M.IsOrdinal ξ ∧ Fseq_space_d I ω ξ D ∧ Brank_d I ω D S c H ∧
      Bpack_d I c T R N F ∧ Btree_d I ω D S T R N F ∧ (∀ y, ¬ M.mem y z) ∧
      ∀ x, M.mem x B → ∃ V, Bsem_d I T R N F x V ∧ (M.mem z V ↔ M.mem x X) ∧
        ∀ W, Bsem_d I T R N F x W → W = V := by
  obtain ⟨ξ,D,c,ord,finite,valid,den⟩ := code
  obtain ⟨H,rank⟩ := brank_exists_l I hZF valid
  obtain ⟨T,R,N,F,pack,tree⟩ := valid
  obtain ⟨z,empty,_⟩ := tree.root
  refine ⟨ξ,D,c,H,T,R,N,F,z,ord,finite,rank,pack,tree,empty,fun x hx => ?_⟩
  obtain ⟨V,val,uniq⟩ := bsem_exists_unique_l I hZF tree.wf N F x
  refine ⟨V,val,?_,uniq⟩
  exact (bsat_root_l I hZF pack tree val empty).symm.trans ((and_iff_right hx).symm.trans (den x).symm)

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory
open Definitional.Project Descriptive InnerModel
universe u
variable {M : Structure.{u}}

noncomputable def Axioms.ad_plus : Sentence := Sentence.ofFormula adp_m adp_m_freeClosed

theoremₛ ad_plus_axiom_sat_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M) :
    M.SatisfiesSentence Axioms.ad_plus ↔ Adp_d I := by
  rw [Structure.satisfiesSentence_iff]
  obtain ⟨x⟩ := M.nonempty
  exact ⟨fun h => (adp_sat_l I hE ⟨Fin.elim0,fun _ => x⟩).mp (h _),
    fun h f => (adp_sat_l I hE ⟨Fin.elim0,f⟩).mpr h⟩

/-- 保持 AD⁺ 的三项定义，另将任意集合上的依赖选择写入同一闭句。 -/
noncomputable def Axioms.ad_plus_dc : Sentence := Sentence.conj Axioms.ad_plus Axioms.dc_axiom

theoremₛ ad_plus_dc_axiom_sat_l :
    M.SatisfiesSentence Axioms.ad_plus_dc ↔
      M.SatisfiesSentence Axioms.ad_plus ∧ M.SatisfiesSentence Axioms.dc_axiom :=
  Sentence.conj_sat_l _ _

theoremₛ ad_plus_dc_real_l (hZF : M.Models ZF) (h : M.SatisfiesSentence Axioms.ad_plus) :
    M.SatisfiesSentence Axioms.dc_real := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain ⟨ω,_,B,_,base,dc,_⟩ := (ad_plus_axiom_sat_l I hZF.1).mp h
  exact (dc_real_axiom_sat_l I hZF.1).mpr ⟨ω,B,base.1,dc⟩

end YesMetaZFC.SetTheory

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ ao_omega_l {ω B} (base : Baire_d I ω B) : ∃ p, Ao_onto_d I B ω p := by
  obtain ⟨z,_,hz⟩ := base.1.1.1
  obtainₛ (point) p, fp, entries := ⟪x ∈ B ↦ v ∈ ω | Rd_entry_d(z,v,x)⟫ using I
  case value =>
    intro x hx
    have fx := (base.2 x).mp hx
    obtain ⟨v,hv,zv⟩ := fx.2.2 z hz
    exact ⟨v,hv,zv,fun y zy => fx.1.2 z _ _ zv zy⟩
  refine ⟨p,fp,fun v hv => ?_⟩
  obtainₛ x, fx, graph := ⟪ω ↦ v⟫ using I via hv
  have hx := (base.2 x).mpr fx
  exact ⟨x,hx,(entries x v).mpr ⟨hx,by balance [graph]⟩⟩

/-- 只保留本方局面的策略与全域策略给出同一胜负。 -/
theoremₛ ao_strategy_iff_l {ω γ F J D W a} (hw : M.IsOmega ω) (ha : M.mem a γ)
    (hist : Fseq_space_d I ω γ F) (runs : M.IsFunctionSpace I D ω γ)
    (turns : ∀ n, M.mem n J ↔ M.mem n ω ∧ Gm_even_d I ω n) :
    Cg_det_d I ω γ F J D W ↔
    ∃ b σ, Gm_strategy_d I b ω γ F σ ∧ ∀ x, M.mem x D →
      Gm_follows_d I b ω σ x → (if b then M.mem x W else ¬ M.mem x W) := by
  have kp := ZF.modelsKP hZF
  constructor
  · have go b σ (h : Cg_win_d I b ω γ F J D W σ) :
        ∃ b σ, Gm_strategy_d I b ω γ F σ ∧ ∀ x, M.mem x D →
          Gm_follows_d I b ω σ x → (if b then M.mem x W else ¬ M.mem x W) := by
      obtain ⟨O,own⟩ := gm_turns_l hZF b ω γ F
      obtain ⟨τ,part,cut⟩ := own.restrict_l kp h.1
      refine ⟨b,τ,⟨O,own,part⟩,fun x hx follows => h.2 x hx ((cg_follows_gm_l hZF turns).mpr ?_)⟩
      exact (own.follows_l kp hw hist (fn0_of_function_l kp ((runs x).mp hx)) cut).mp follows
    exact fun h => h.elim (fun ⟨σ,w⟩ => go true σ w) (fun ⟨σ,w⟩ => go false σ w)
  · rintro ⟨b,σ,⟨O,own,part⟩,win⟩
    obtain ⟨τ,fn,entries⟩ := Gm_strategy_d.totalize_l hZF (F := F) part ha
    have result : Cg_win_d I b ω γ F J D W τ := by
      refine ⟨fn,fun x hx follows => win x hx ?_⟩
      have gf := (cg_follows_gm_l hZF turns).mp follows
      intro i hi turn s rest v iv
      have fs := rest.isSetFunctionFromTo ((runs x).mp hx) (hw.transitive kp i hi)
      have hs := (own s).mpr ⟨(hist s).mpr ⟨i,hi,fs⟩,i,hi,fn0_of_function_l kp fs,turn⟩
      exact ((entries s v).mp (gf i hi turn s rest v iv)).2.elim And.right (fun h => (h.1 hs).elim)
    cases b with
    | true => exact Or.inl ⟨τ,result⟩
    | false => exact Or.inr ⟨τ,result⟩

/-- 在 γ = ω 的恒等原像上读回原始的整数步决定性。 -/
theoremₛ Ao_det_d.integers_l {ω S B J X} (base : Adp_base_d I ω S B J) (sub : M.MemberSubset X B)
    (h : Ao_det_d I ω S B J X) : Det_d I ω B S X := by
  have kp := ZF.modelsKP hZF
  obtain ⟨p,onto⟩ := ao_omega_l hZF base.1
  obtain ⟨f,fn,read⟩ := fn0_identity_l kp B
  obtain ⟨a,_,ha⟩ := base.1.1.1.1
  have cont : Ao_cont_d I S S B B f := by
    refine ⟨fn0_function_l kp fn,fun x y s xy hs sy => ?_⟩
    have e := ((read x y).mp xy).2
    exact ⟨s,hs,e.symm ▸ sy,fun u v uv su => ((read u v).mp uv).2 ▸ su⟩
  have pre : Ip_d I B f X X := by
    intro x
    exact ⟨fun hx => ⟨sub _ hx,x,(read _ _).mpr ⟨sub _ hx,rfl⟩,hx⟩,
      fun ⟨_,y,xy,hy⟩ => ((read x y).mp xy).2.symm ▸ hy⟩
  rcases h ω p S B f X ⟨base.1.1.isOrdinal kp,⟨a,ha⟩,onto,base.2.1,base.1.2,cont,pre⟩ with
    ⟨σ,win⟩ | ⟨σ,win⟩
  · exact Or.inl ⟨σ,cg_win_gm_l hZF base.2.2 win⟩
  · exact Or.inr ⟨σ,cg_win_gm_l hZF base.2.2 win⟩

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory
open Definitional.Project Descriptive InnerModel
universe u

theoremₛ ad_plus_ad_l {M : Structure.{u}} (hZF : M.Models ZF) (h : M.SatisfiesSentence Axioms.ad_plus) :
    M.SatisfiesSentence Axioms.ad_axiom := by
  obtain ⟨ω,S,B,_,base,_,all⟩ := (ad_plus_axiom_sat_l (kp_pair_l (ZF.modelsKP hZF)) hZF.1).mp h
  exact (ad_axiom_sat_l (ZF.modelsKP hZF)).mpr
    ⟨ω,B,S,base.1,base.2.1,fun X sub => (all X sub).2.integers_l hZF base sub⟩

end YesMetaZFC.SetTheory
