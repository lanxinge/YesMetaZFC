import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax
import YesMetaZFC.SetTheory.Descriptive.Game.GameShift
import YesMetaZFC.SetTheory.InnerModel.Relative.PayoffModelMinimum
import YesMetaZFC.SetTheory.Descriptive.Game.GameWitness
import YesMetaZFC.Model.SetTheory.Truth.SetTruthReals
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative
import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate
open scoped YesMetaZFC.Tactic.Slim

/-! # L(A, ℝ) 和 L(ℝ) 的 AD 公式与实际模型语义

`lar_ad_m` 保留谓词参数，`lr_ad_m` 是原来的无参闭句。两者都将 AD
相对化到相应的 Jensen 并类。种子、语义和有界反例的构造只使用 ZF。
-/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Descriptive
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)

private theoremₛ la_ad_sat_l (S : M.Domain) (hS : M.TransitiveSet S) {d}
    (ρ : Env M d) (T : Term d) (hT : T.eval ρ = S) :
    Formula.satisfies ρ (la_rel_m (ad_m kpair_convention_l) T Fin.elim0) ↔
      (la_model_l S (ZF.models_kpi_l hZF)).SatisfiesSentence Axioms.ad_axiom := by
  let η : Env (la_model_l S (ZF.models_kpi_l hZF)) 0 :=
    ⟨Fin.elim0, fun _ => ⟨S, la_seed_l S (ZF.models_kpi_l hZF)⟩⟩
  have h := la_rel_sat_l (ZF.models_kpi_l hZF) S hS (ad_m kpair_convention_l) ad_closed_l η ρ T Fin.elim0 hT (fun i => Fin.elim0 i)
  exact h.trans ((ad_sat_l (kp_pair_l (ZF.modelsKP (la_model_zf_l S hZF hS)))
    (la_model_ext_l S (ZF.models_kpi_l hZF) hS) η).trans (ad_axiom_sat_l (ZF.modelsKP (la_model_zf_l S hZF hS))).symm)

noncomputable def lr_ad_m : Formula 1 0 := .existsE (.existsE (.existsE
  (.conj (baire_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 1))
    (.conj (tc_m (.bound 1) .newest)
      (la_rel_m (ad_m kpair_convention_l) .newest Fin.elim0)))))

theoremₛ lr_ad_closed_l : lr_ad_m.FreeClosed := by
  simp only [lr_ad_m, Definitional.Formula.FreeClosed]
  exact ⟨baire_free_l _ _ rfl rfl, tc_m_freeClosed _ _ rfl rfl,
    la_rel_closed_l _ ad_closed_l _ _ rfl (fun i => Fin.elim0 i)⟩

theoremₛ lr_ad_sat_l (ρ : Env M 0) : Formula.satisfies ρ lr_ad_m ↔
    (InnerModel.Relative.lr_model_l hZF).SatisfiesSentence Axioms.ad_axiom := by
  simp only [lr_ad_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    baire_sat_l (kp_pair_l (ZF.modelsKP hZF)) hZF.1, tc_sat_l]
  constructor
  · rintro ⟨ω, B, S, hB, hS, ht⟩
    have h : Lr_seed_d hZF ω B S := ⟨hB, hS⟩
    rw [lr_model_eq_l hZF h]
    balance [Iff.mp, la_ad_sat_l, hS.1, Eq.refl]
  · intro ht
    haveₛ⟨ω, B, S, h⟩ := lr_seed_exists_l hZF
    rw [lr_model_eq_l hZF h] at ht
    exact_pack ⟨ω, B, S, h.1, h.2, (la_ad_sat_l hZF S h.2.1 _ .newest rfl).mpr ht⟩

/-- 一个自由槽位指向地面谓词 A，其余对象由一阶量词绑定。 -/
noncomputable def lar_ad_m : Formula 1 1 := .existsE (.existsE (.existsE
  (.conj (baire_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 1))
    (.conj (lar_tc_m (.bound 3) (.bound 1) .newest)
      (la_rel_m (ad_m kpair_convention_l) .newest Fin.elim0)))))

theoremₛ lar_ad_closed_l : lar_ad_m.FreeClosed := by
  simp only [lar_ad_m,Definitional.Formula.FreeClosed]
  exact ⟨baire_free_l _ _ rfl rfl,lar_tc_m_freeClosed _ _ _ rfl rfl rfl,
    la_rel_closed_l _ ad_closed_l _ _ rfl (fun i => Fin.elim0 i)⟩

theoremₛ lar_ad_sat_l (ρ : Env M 1) : Formula.satisfies ρ lar_ad_m ↔
    (lar_model_l hZF (ρ.bound 0)).SatisfiesSentence Axioms.ad_axiom := by
  simp only [lar_ad_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    baire_sat_l (kp_pair_l (ZF.modelsKP hZF)) hZF.1,lar_tc_sat_l]
  constructor
  · rintro ⟨ω,B,S,space,tc,truth⟩
    have seed : Lar_seed_d hZF ω (ρ.bound 0) B S := ⟨space,tc⟩
    rw [lar_model_eq_l hZF seed]
    exact (la_ad_sat_l hZF S seed.2.1 (((ρ.push ω).push B).push S) .newest rfl).mp truth
  · intro h
    obtain ⟨ω,B,S,seed⟩ := lar_seed_exists_l hZF (ρ.bound 0)
    rw [lar_model_eq_l hZF seed] at h
    exact ⟨ω,B,S,seed.1,seed.2,(la_ad_sat_l hZF S seed.2.1 (((ρ.push ω).push B).push S) .newest rfl).mpr h⟩

/-! 固定任意一个合法种子后，`L(ℝ)` 的 AD 目标精确降为同一载体上的 `L[A]` 目标。 -/
theoremₛ lr_ad_iff_seed_l {ω B S} (h : Lr_seed_d hZF ω B S) :
    (InnerModel.Relative.lr_model_l hZF).SatisfiesSentence Axioms.ad_axiom ↔
      (la_model_l S (ZF.models_kpi_l hZF)).SatisfiesSentence Axioms.ad_axiom := by
  rw [lr_model_eq_l hZF h]

end YesMetaZFC.SetTheory.InnerModel.Relative

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
universe u

noncomputable def Axioms.lr_ad : Sentence := Sentence.ofFormula lr_ad_m lr_ad_closed_l

theoremₛ lr_ad_axiom_sat_l {M : Structure.{u}} (hZF : M.Models ZF) :
    M.SatisfiesSentence Axioms.lr_ad ↔ (InnerModel.Relative.lr_model_l hZF).SatisfiesSentence Axioms.ad_axiom := by
  rw [Structure.satisfiesSentence_iff]
  constructor
  · intro h
    obtain ⟨x⟩ := M.nonempty
    exact (lr_ad_sat_l hZF ⟨Fin.elim0, fun _ => x⟩).mp (h (fun _ => x))
  · exact fun h f => (lr_ad_sat_l hZF ⟨Fin.elim0, f⟩).mpr h

theoremₛ lr_ad_axiom_of_seed_l .. (hZF)
    {ω B S} (seed : Lr_seed_d hZF ω B S)
    (had : (la_model_l S (ZF.models_kpi_l hZF)).SatisfiesSentence Axioms.ad_axiom) :
    M.SatisfiesSentence Axioms.lr_ad := by
  rw [lr_ad_axiom_sat_l hZF, lr_ad_iff_seed_l hZF seed]
  exact had

theoremₛ lr_ad_of_seed_AD_d .. (hZF) (seed)
    (had : Descriptive.AD_d
      (InnerModel.kp_pair_l (ZF.modelsKP (la_model_zf_l S hZF seed.2.1)))) :
    M.SatisfiesSentence Axioms.lr_ad := by
  balance [lr_ad_axiom_of_seed_l, Iff.mpr, ad_axiom_sat_l, seed.2.1]

theoremₛ lr_ad_of_seed_det_l .. (hZF)
    {ω B S} (seed)
    {ω' B' T'}
    (hB : Baire_d (kp_pair_l (ZF.modelsKP (la_model_zf_l S hZF seed.2.1))) ω' B')
    (hT : Fseq_space_d (kp_pair_l (ZF.modelsKP (la_model_zf_l S hZF seed.2.1))) ω' ω' T')
    (all : ∀ A, (la_model_l S (ZF.models_kpi_l hZF)).MemberSubset A B' →
      Det_d (kp_pair_l (ZF.modelsKP (la_model_zf_l S hZF seed.2.1))) ω' B' T' A) :
    M.SatisfiesSentence Axioms.lr_ad := by
  apply lr_ad_of_seed_AD_d hZF seed
  balance via []

end YesMetaZFC.SetTheory

/-! ## 完整旧收益表的有界核验

遍历实际代码方块与 Jensen 图中的条目；合法参数处的表值必须满足
同一个完整收益方程。图对全部旧代码有值，故此有界检查推出全局覆盖，
无需把覆盖性或完整幂集留作见证外的假设。
-/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Descriptive
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

variable (hE : Extensional M) (φ : Formula 1 4) (hc : φ.FreeClosed) in
set_predicate Jp_table_d / jp_table_m (S B a c P F t X K H W) in M using hE, φ, hc :=
  ⟪Fn0_d(c, P, F) ∧ (∀ n ∈ c, ∀ p ∈ X, ∀ γ ∈ t, ∀ q ∈ t, ∀ Y ∈ W, ∀ A ∈ P,
    kpair0_sat_l(p, γ, q) → rd_entry0_sat_l(p, n, K) → rd_entry0_sat_l(γ, Y, H) → rd_entry0_sat_l(n, A, F) →
    S ∈ Y → B ∈ Y → a ∈ Y → q ∈ Y → Jp_value_d(S, B, a, q, Y, A))⟫

@[simp] theoremₛ jp_table_closed_l {d} (φ : Formula 1 4) (hc : φ.FreeClosed) (S B a c P F t X K H W : Term d)
    (hs : S.freeSupport = []) (hb : B.freeSupport = []) (ha : a.freeSupport = []) (hc' : c.freeSupport = [])
    (hp : P.freeSupport = []) (hf : F.freeSupport = []) (ht : t.freeSupport = []) (hx : X.freeSupport = [])
    (hk : K.freeSupport = []) (hh : H.freeSupport = []) (hw : W.freeSupport = []) :
    (jp_table_m φ S B a c P F t X K H W).FreeClosed := by
  simp -implicitDefEqProofs [jp_table_m,Definitional.Formula.FreeClosed,hc,hs,hb,ha,hc',hp,hf,ht,hx,hk,hh,hw]

theoremₛ jp_table_delta_l .. (φ S B a c P F t X K H W) :
    (jp_table_m φ S B a c P F t X K H W).IsDelta0 := by
  refine .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _
    (.forallMem _ (.forallMem _ (.forallMem _ ?_))))))
  exact .imp (kpair0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
    (.imp (rd_entry0_delta_l ..) (.imp (.mem _ _) (.imp (.mem _ _) (.imp (.mem _ _) (.imp (.mem ..) (jp_value_delta_l ..))))))))

theoremₛ Jp_table_d.cover_l {φ} {S B a c P F t X η K D H W}
    (square : Oc_square_d t X η K) (cert : Rc_cert_d ja_op_s (ja_env_l S) D H W)
    (ht : M.mem t D) (hc : M.mem c η) (table : Jp_table_d φ S B a c P F t X K H W) :
    ∀ d, M.mem d c → ∀ A, Jp_d I φ S B a d A → Rd_entry_d d A F := by
  intro d hd A present
  have hη := square.2.2.1.transitive c hc d hd
  haveₛ⟨p,hp,γ,hγ,q,hq,Y,hY,pair,pc,layer,hs,base,param,index,value⟩ :=
    (jp_local_iff_l hZF square cert ht hη).mp present
  chaseₛ [table.1] at d as ⟨A',hA',edge⟩
  have actual := table.2 d hd p hp γ hγ q hq Y hY A' hA' pair pc layer edge hs base param index
  balance [actual.unique_l, hZF.1]

theoremₛ Jp_min_d.table_l {φ} (hcφ : φ.FreeClosed) {ω S B T a c t X η K D H W}
    (hw : M.IsOmega ω) (least : Jp_min_d I φ ω S B T a c)
    (square cert ht) (hc : M.mem c η) :
    ∃ P F, Jp_table_d φ S B a c P F t X K H W ∧ ∀ d A, Rd_entry_d d A F → Det_d I ω B T A := by
  haveₛ⟨P,F,_,fn,cover,values⟩ := jp_family_l hZF φ hcφ S B a c
  refine ⟨P,F,⟨fn,?_⟩,?_⟩
  · intro d hd p hp γ hγ q hq Y hY A hA pair pc layer edge hs base param index
    haveₛ⟨A',value⟩ := jp_value_exists_l (ZF.modelsKP hZF) φ hcφ S B a q Y
    have present : Jp_d I φ S B a d A' :=
      (jp_local_iff_l hZF square cert ht (square.2.2.1.transitive c hc d hd)).mpr
        ⟨p,hp,γ,hγ,q,hq,Y,hY,pair,pc,layer,hs,base,param,index,value⟩
    chaseₛ
  · intro d A edge
    rcases values d A edge with present | empty
    · exact Classical.byContradiction (fun no => least.2 d (fn.bound_l edge).1 ⟨A,present,no⟩)
    · exact Or.inr (gm_trivial_l I hZF hw empty).2

end YesMetaZFC.SetTheory.InnerModel.Relative

/-! ## 最小坏收益的合并有界检查

实际规范代码方块、原 Jensen 递归证书、当前收益、完整旧收益表及博弈
判断共用一个 Δ₀ 矩阵。全部对象仍由原构造生产，不将覆盖假设留在矩阵外。
-/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Descriptive
universe u
variable {M : Structure.{u}}
set_predicate Jp_games_d / jp_games_m (ω B T E V c P F A) in M :=
  ⟪Fn0_d(c, P, F) ∧ ¬ gs_det_sat_l(ω, B, T, E, V, A) ∧ (∀ n ∈ c, ∀ D ∈ P, rd_entry0_sat_l(n, D, F) →
    gs_det_sat_l(ω, B, T, E, V, D))⟫

theoremₛ jp_games_delta_l {d} (ω B T E V c P F A : Term d) : (jp_games_m ω B T E V c P F A).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (.neg (gs_det_delta_l ..))
    (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (gs_det_delta_l ..)))))

variable (hKP : M.Models KP) (φ : Formula 1 4) (hc : φ.FreeClosed) in
/-- 槽位依次为 ω、种子、实数族、局面、实数参数、代码、收益、
局面编号、偶数集合、表值域、收益图、方块边长、方块、序型、代码图、递归域、层图、递归界。 -/
set_predicate Jp_check_d / jp_check_m (ω S B T a c A E V P F t X η K D H W) in M using hKP, hKP.1, φ, hc :=
  ⟪oc_square_sat_l(t, X, η, K) ∧ ja_cert_sat_l(S, D, H, W) ∧ t ∈ D ∧ c ∈ η ∧
    Jp_local_d(S, B, a, c, A, t, X, K, H, W) ∧ Jp_table_d(S, B, a, c, P, F, t, X, K, H, W) ∧
    Jp_games_d(ω, B, T, E, V, c, P, F, A)⟫

noncomputable defₛ jp_check0_m (φ : Formula 1 4) : Formula 1 18 :=
  jp_check_m φ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
    (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 14) (.bound 15) (.bound 16) (.bound 17)

theoremₛ jp_check0_sat_l (hKP : M.Models KP) (φ) (hc : φ.FreeClosed) (ρ : Env M 18) :
    Formula.satisfies ρ (jp_check0_m φ) ↔
      Jp_check_d φ (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) (ρ.bound 5) (ρ.bound 6) (ρ.bound 7) (ρ.bound 8)
        (ρ.bound 9) (ρ.bound 10) (ρ.bound 11) (ρ.bound 12) (ρ.bound 13) (ρ.bound 14) (ρ.bound 15) (ρ.bound 16) (ρ.bound 17) :=
  by balance [jp_check_sat_l]

theoremₛ jp_check0_closed_l (φ hc) : (jp_check0_m φ).FreeClosed := by
  closedₛ [jp_check0_m, hc]

theoremₛ jp_check_delta_l {d} (φ : Formula 1 4) (ω S B T a c A E V P F t X η K D H W : Term d) :
    (jp_check_m φ ω S B T a c A E V P F t X η K D H W).IsDelta0 :=
  .conj (oc_square_delta_l ..) (.conj (ja_cert_delta_l ..) (.conj (.mem _ _) (.conj (.mem _ _)
    (.conj (jp_local_delta_l ..) (.conj (jp_table_delta_l ..) (jp_games_delta_l ..))))))

theoremₛ Jp_min_d.check_l (hZF : M.Models ZF) {φ} (hcφ : φ.FreeClosed)
    {ω S B T a c A}
    (space : Baire_d (kp_pair_l (ZF.modelsKP hZF)) ω B)
    (finite : Fseq_space_d (kp_pair_l (ZF.modelsKP hZF)) ω ω T)
    (least : Jp_min_d (kp_pair_l (ZF.modelsKP hZF)) φ ω S B T a c)
    (present : Jp_d (kp_pair_l (ZF.modelsKP hZF)) φ S B a c A) :
    ∃ E V P F t X η K D H W, Gs_base_d ω B T E V ∧
      Gs_number_d (kp_pair_l (ZF.modelsKP hZF)) ω T E ∧
      Jp_check_d φ ω S B T a c A E V P F t X η K D H W := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  have original := present
  haveₛ⟨γ,q,Y,code,_⟩ := original
  haveₛ⟨t,X,η,K,p,square,_,_,pc⟩ := oc_pair_square_l hZF code
  have hc : M.mem c η := (square.2.2.2.1.bound_l pc).2
  haveₛ⟨D,H,W,cert,ht⟩ := ja_initial_certificate_l (ZF.models_kpi_l hZF) S t
  haveₛ⟨P,F,table,all⟩ := least.table_l via [space.1]
  haveₛ⟨A',define,negative⟩ := least.1
  have no : ¬ Det_d I ω B T A := (present.unique_l hZF define).symm ▸ negative
  haveₛ⟨E,V,number,_,parity⟩ := gs_setup_l I hZF space.1 finite
  have index := number.function
  have games : Jp_games_d ω B T E V c P F A :=
    ⟨table.1,fun h => no ((gs_det_iff_l hZF space finite index parity).mpr h),
      fun _ _ _ _ edge => (gs_det_iff_l hZF space finite index parity).mp (all _ _ edge)⟩
  exact_pack ⟨E,V,P,F,t,X,η,K,D,H,W,(gs_base_iff_l hZF space).mpr ⟨finite,index,parity⟩,number,
    square,cert,ht,hc,by balance [Iff.mp, jp_local_iff_l] ,table,games⟩

/-- 基础数据与有界代码矩阵共同恢复原收益、全局最小性及原非决定性。 -/
theoremₛ Jp_check_d.sound_l (hZF) {φ} {ω S B T a c A E V P F t X η K D H W}
    (space) (base : Gs_base_d ω B T E V)
    (check : Jp_check_d φ ω S B T a c A E V P F t X η K D H W) :
    let I := kp_pair_l (ZF.modelsKP hZF)
    Jp_d I φ S B a c A ∧ Jp_min_d I φ ω S B T a c ∧ ¬ Det_d I ω B T A := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  haveₛ⟨finite,index,parity⟩ := (gs_base_iff_l hZF space).mp base
  haveₛ⟨square,cert,ht,hc,row,table,games⟩ := check
  have present := (jp_local_iff_l hZF square cert ht hc).mpr row
  have cover := table.cover_l hZF square cert ht hc
  have no : ¬ Det_d I ω B T A := fun h => games.2.1 ((gs_det_iff_l hZF space finite index parity).mp h)
  refine ⟨present,⟨⟨A,present,no⟩,?_⟩,no⟩
  rintro d hd ⟨A',code,negative⟩
  have edge := cover d hd A' code
  exact negative ((gs_det_iff_l hZF space finite index parity).mpr
    (games.2.2 d hd A' (games.1.bound_l edge).2 edge))

end YesMetaZFC.SetTheory.InnerModel.Relative

/-! ## 最小坏收益的有界证书

谓词 U 单独作为首参，其余十八个槽位依次保留原收益、层图、策略和博弈数据。
-/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Descriptive
universe u
variable {M : Structure.{u}}

structure Jp_counter_d (φ : Formula 1 4) (U : M.Domain) (v : Fin 18 → M.Domain) : Prop where
  binary : Bc_binary_d (v 0) (v 4)
  sub : M.MemberSubset U (v 2)
  seed : Rf_lar_seed0_d (v 0) U (v 2) (v 1)
  base : Gs_base_d (v 0) (v 2) (v 3) (v 7) (v 8)
  check : Jp_check_d φ (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)
    (v 9) (v 10) (v 11) (v 12) (v 13) (v 14) (v 15) (v 16) (v 17)

variable (hKP : M.Models KP) (φ : Formula 1 4) (hc : φ.FreeClosed) in
set_predicate Jp_counter_fields_d / jp_counter_m (U ω S B T a c A E V P F t X η K D H W)
    bound in M using hKP, hKP.1, φ, hc satisfies jp_counter_read_l :=
  ⟪bc_binary_sat_l(ω, a) ∧ U ⊆ B ∧ Rf_lar_seed0_d(ω, U, B, S) ∧ Gs_base_d(ω, B, T, E, V) ∧
    Jp_check_d(ω, S, B, T, a, c, A, E, V, P, F, t, X, η, K, D, H, W)⟫

theoremₛ jp_counter_closed_l {φ} (hc : φ.FreeClosed) : (jp_counter_m φ).FreeClosed :=
  jp_counter_m_freeClosed φ hc

theoremₛ jp_counter_delta_l (φ : Formula 1 4) : (jp_counter_m φ).IsDelta0 :=
  .conj (bc_binary_delta_l ..) (.conj (.atom ..) (.conj (rf_lar_seed0_delta_l ..)
    (.conj (gs_base_delta_l ..) (jp_check_delta_l ..))))

theoremₛ jp_counter_sat_l (hKP : M.Models KP) .. (hc) (ρ : Env M 19) :
    Formula.satisfies ρ (jp_counter_m φ) ↔ Jp_counter_d φ (ρ.bound 0) (fun i => ρ.bound i.succ) := by
  rw [jp_counter_read_l hKP φ hc, Jp_counter_fields_d]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩,fun h => ⟨h.binary,h.sub,h.seed,h.base,h.check⟩⟩

/-- 在实际内模型中构造反例，沿传递包含只搬运有界矩阵。 -/
theoremₛ lar_counterexample_data_l (hZF : M.Models ZF) {ω U B S}
    (seed : Lar_seed_d hZF ω U B S) (pred : M.MemberSubset U B)
    (bad : ¬ (la_model_l S (ZF.models_kpi_l hZF)).SatisfiesSentence Axioms.ad_axiom) :
    ∃ v : Fin 18 → M.Domain, v 0 = ω ∧ v 1 = S ∧ v 2 = B ∧ Jp_counter_d lr_payoff_m U v ∧
      Gs_number_d (kp_pair_l (ZF.modelsKP hZF)) (v 0) (v 3) (v 7) := by
  let D := la_model_l S (ZF.models_kpi_l hZF)
  have hD : D.Models ZF := la_model_zf_l S hZF seed.2.1
  let J := kp_pair_l (ZF.modelsKP hD)
  obtain ⟨w,u,b,s,ew,eu,eb,es,native,self⟩ := lar_native_l hZF seed
  have inside : D.MemberSubset u b := fun y hy =>
    show M.mem y.val b.val from eb.symm ▸ pred y.val (eu ▸ (show M.mem y.val u.val from hy))
  obtain ⟨T,finite⟩ := ZF.fseq_space_exists_l J hD native.1.1 w
  have counter : ∃ A : D.Domain, D.MemberSubset A b ∧ ¬ Det_d J w b T A := by
    apply Classical.byContradiction
    intro none
    exact bad ((ad_axiom_sat_l (ZF.modelsKP hD)).mpr ⟨w,b,T,native.1,finite,fun A sub =>
      Classical.byContradiction (fun no => none ⟨A,sub,no⟩)⟩)
  obtain ⟨Y,sub,no⟩ := counter
  obtain ⟨a,c,A,real,binary,least,present,_⟩ :=
    jp_min_payoff_l hD native inside ⟨Y,self Y⟩ sub no
  haveₛ⟨E,V,P,F,t,X,η,K,C,H,W,base,number,check⟩ := least.check_l hD lr_payoff_closed_l native.1 finite present
  let v : Fin 18 → D.Domain := [w,s,b,T,a,c,A,E,V,P,F,t,X,η,K,C,H,W].get
  have shape := (rf_lar_seed0_iff_l (ZF.modelsKP hD) (native.1.1.transitive (ZF.modelsKP hD))
    (fun r hr => fn0_of_function_l (ZF.modelsKP hD) ((native.1.2 r).mp hr)) ⟨a,real⟩ inside).mpr native.2
  let ρ : Env D 19 := ⟨Fin.cases u v,fun _ => w⟩
  have sat := (jp_counter_sat_l (ZF.modelsKP hD) lr_payoff_closed_l ρ).mpr ⟨binary,inside,shape,base,check⟩
  have transferred := (fillₛ la_model_delta_l .. seed.2.1 (jp_counter_delta_l lr_payoff_m) ρ).mp sat
  have data : Jp_counter_d lr_payoff_m u.val (fun i => (v i).val) :=
    (jp_counter_sat_l (ZF.modelsKP hZF) lr_payoff_closed_l _).mp transferred
  have number' := number.image_l hD hZF (Subtype.val : D.Domain → M.Domain)
    (fun _ _ eq => Subtype.ext eq) (la_full_l S (ZF.models_kpi_l hZF) seed.2.1) native.1.1
  exact ⟨fun i => (v i).val,ew,es,eb,eu ▸ data,number'⟩

theoremₛ lr_counterexample_data_l (hZF : M.Models ZF) (bad : ¬ M.SatisfiesSentence Axioms.lr_ad) :
    ∃ v : Fin 18 → M.Domain, Lr_seed_d hZF (v 0) (v 2) (v 1) ∧ Jp_counter_d lr_payoff_m (v 2) v ∧
      Gs_number_d (kp_pair_l (ZF.modelsKP hZF)) (v 0) (v 3) (v 7) := by
  obtain ⟨ω,B,S,seed⟩ := lr_seed_exists_l hZF
  have native : Lar_seed_d hZF ω B B S :=
    ⟨seed.1,lar_tc_self_iff_l.mpr seed.2⟩
  obtain ⟨v,ew,es,eb,data,number⟩ := lar_counterexample_data_l hZF native (fun _ h => h)
    (fun h => bad (lr_ad_axiom_of_seed_l hZF seed h))
  exact ⟨v,by rw [ew,eb,es]; exact seed,eb.symm ▸ data,number⟩

end YesMetaZFC.SetTheory.InnerModel.Relative

/-! ## 传递见证上的正负成员查询

内层十六个见证和外层四个参数合成有界矩阵。只要见证集传递，
其有界部分可以直接读回，不用对序数码或实数点另作坍塌和解码。
-/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Descriptive Internal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

theoremₛ st_exists_block_l {Q : M.Domain} {n d} (φ : Formula 1 (n+d)) (x : Fin d → M.Domain) :
    St_d Q (rb_exists_m φ) x ↔ ∃ y : Fin n → M.Domain, St_d Q φ (Fin.addCases y x) := by
  constructor
  · rintro ⟨ne,ρ,values,truth⟩
    obtain ⟨v,h⟩ := (rb_exists_sat_l ρ φ).mp truth
    refine ⟨fun i => (v i).val,ne,⟨Fin.addCases v ρ.bound,ρ.free⟩,?_,h⟩
    exact Fin.addCases (fun i => by simp) (fun i => by simp [values])
  · rintro ⟨y,ne,ρ,values,truth⟩
    let η : Env (rt_model_l Q ne) d := ⟨fun j => ρ.bound (Fin.natAdd n j),ρ.free⟩
    refine ⟨ne,η,fun i => by simp [η,values],(rb_exists_sat_l η φ).mpr
      ⟨fun j => ρ.bound (j.castAdd d),?_⟩⟩
    have eq : (⟨Fin.addCases (fun j : Fin n => ρ.bound (j.castAdd d)) η.bound,η.free⟩ :
        Env (rt_model_l Q ne) (n+d)) = ρ := by
      rw [Env.mk.injEq]
      exact ⟨funext (Fin.addCases (fun i => by simp) (fun i => by simp [η])),rfl⟩
    rw [eq]
    exact truth

noncomputable defₛ Jp_sign_d (p : Bool) (x W : M.Domain) : Prop := if p then M.mem x W else ¬ M.mem x W

variable (hKP : M.Models KP) (φ : Formula 1 4) (p : Bool) (hc : φ.FreeClosed) in
set_predicate Jp_matrix_d / jp_matrix_m (ω S T c Y E V P F t X η K D H W A B a x) bound in M
    using hKP,hKP.1,φ,hc satisfies jp_matrix_read_l :=
  ⟪omega0_sat_l(ω) ∧ Rf_lar_seed0_d(ω, A, B, S) ∧ Gs_base_d(ω, B, T, E, V) ∧
    Jp_check_d(ω, S, B, T, a, c, Y, E, V, P, F, t, X, η, K, D, H, W) ∧
    (if p then x ∈ Y else x ∉ Y)⟫

theoremₛ jp_matrix_delta_l (φ : Formula 1 4) (p : Bool) : (jp_matrix_m φ p).IsDelta0 := by
  refine .conj (omega0_delta_l ..) (.conj (rf_lar_seed0_delta_l ..)
    (.conj (gs_base_delta_l ..) (.conj (jp_check_delta_l ..) ?_)))
  cases p
  · exact .neg (.mem ..)
  · exact .mem ..

noncomputable defₛ jp_signed_m (φ p) : Formula 1 4 := rb_exists_m (n := 16) (jp_matrix_m φ p)

@[simp] theoremₛ jp_signed_closed_l {φ} (hc : φ.FreeClosed) (p) : (jp_signed_m φ p).FreeClosed :=
  (rb_exists_closed_l _).mpr (jp_matrix_m_freeClosed φ p hc)

/-- 在同一个相对并类中求证一个带谓词和实数参数的传递见证。 -/
noncomputable defₛ Dr_lar_truth_d {n} (A B : M.Domain) (φ : Formula 1 (n+2)) (x : Fin n → M.Domain) : Prop :=
  (∀ i, M.mem (x i) B) ∧ M.MemberSubset A B ∧ ∃ S, Lar_tc_d A B S ∧
    ∃ Q, La_d S Q ∧ M.TransitiveSet Q ∧ St_d Q φ (Fin.cases A (Fin.cases B x))

variable (hKP : M.Models KP) {n : Nat} (φ : Formula 1 (n+2)) (hc : φ.FreeClosed) in
set_predicate Dr_lar_fields_d / dr_lar_m (A B x:n) in M using hKP, φ, hc satisfies dr_lar_read_l :=
  ⟪st_params_sat_l(B, x) ∧ A ⊆ B ∧ ∃ S, Lar_tc_d(A, B, S) ∧
    ∃ Q, la_sat_l(S, Q) ∧ Formula.satisfies_isTransitive_iff(Q) ∧ st_sat_l(Q, consₛ(A, consₛ(B, x)))⟫

@[simp] theoremₛ dr_lar_closed_l {n d} (φ : Formula 1 (n+2)) (hc : φ.FreeClosed)
    (A B : Term d) (x : Fin n → Term d) (ha : A.freeSupport = []) (hb : B.freeSupport = [])
    (hx : ∀ i, (x i).freeSupport = []) : (dr_lar_m φ A B x).FreeClosed := by
  balance [dr_lar_m_freeClosed]

theoremₛ dr_lar_sat_l (hM : M.Models KP) {n d} (φ : Formula 1 (n+2)) (hc : φ.FreeClosed)
    (ρ : Env M d) (A B : Term d) (x : Fin n → Term d) :
    Formula.satisfies ρ (dr_lar_m φ A B x) ↔ Dr_lar_truth_d (A.eval ρ) (B.eval ρ) φ (fun i => (x i).eval ρ) := by
  rw [dr_lar_read_l hM φ hc,Dr_lar_fields_d,Dr_lar_truth_d]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun S =>
    and_congr_right fun _ => exists_congr fun Q => and_congr_right fun _ => and_congr_right fun _ => ?_
  apply iff_of_eq
  apply congrArg (St_d Q φ)
  rowₛ

noncomputable def dr_lar_query_m {n} (φ : Formula 1 (n+2)) : Formula 1 (n+2) :=
  dr_lar_m φ (.bound 0) (.bound 1) (fun i => .bound i.succ.succ)

theoremₛ dr_lar_query_closed_l {n} {φ : Formula 1 (n+2)} (hc : φ.FreeClosed) :
    (dr_lar_query_m φ).FreeClosed := dr_lar_closed_l φ hc _ _ _ rfl rfl (fun _ => rfl)

theoremₛ dr_lar_query_sat_l (hM : M.Models KP) {n} {φ : Formula 1 (n+2)} (hc : φ.FreeClosed)
    (ρ : Env M (n+2)) : Formula.satisfies ρ (dr_lar_query_m φ) ↔
      Dr_lar_truth_d (ρ.bound 0) (ρ.bound 1) φ (fun i => ρ.bound i.succ.succ) :=
  dr_lar_sat_l hM φ hc ρ (.bound 0) (.bound 1) (fun i => .bound i.succ.succ)

/-- 目标只需外延性。层证书和传递见证沿成员满映射一同上传，
不假定反射测试壳本身满足 KP。 -/
theoremₛ Dr_lar_truth_d.formula_image_l (hM : M.Models KP) (hN : Extensional N)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ z, M.mem z a ∧ e z = y)
    {D A B} (trans : M.TransitiveSet D)
    (reals : ∀ f, M.mem f B → Fn0_d D D f) (ne : ∃ f, M.mem f B)
    {n} {φ : Formula 1 (n+2)} (hc : φ.FreeClosed) {x} (truth : Dr_lar_truth_d A B φ x) :
    Formula.satisfies (⟨Fin.cases (e A) (Fin.cases (e B) (fun i => e (x i))),fun _ => e B⟩ : Env N (n+2))
      (dr_lar_query_m φ) := by
  let ρ : Env M (n+2) := ⟨Fin.cases A (Fin.cases B x),fun _ => B⟩
  let η := image_env_l e ρ
  obtain ⟨params,sub,S,tc,Q,⟨α,W,layer,qW⟩,tq,sat⟩ := truth
  have tc' := tc.image_l hM hN e inj full trans reals ne sub
  have la : Formula.satisfies ((η.push (e S)).push (e Q)) (la_m (.bound 1) .newest) := by
    simp only [la_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,ja_value_sat_l,
      Formula.satisfies_mem_iff,Definitional.Term.eval_weaken]
    refine ⟨e α,e W,?_,ja_value_image_l e inj full layer.2,(image_member_l e inj full).mpr qW⟩
    have old := (KP.ord0_sat_l hM ((((ρ.push S).push Q).push α).push W) (.bound 1)).mpr layer.1
    have moved := (delta0_image_l e inj full (KP.ord0_delta_l (.bound 1)) _).mp old
    simpa only [image_env_push_l] using! moved
  have env : η = (⟨Fin.cases (e A) (Fin.cases (e B) (fun i => e (x i))),fun _ => e B⟩ : Env N (n+2)) := by
    rw [Env.mk.injEq]
    exact ⟨by rowₛ,rfl⟩
  rw [← env]
  simp only [dr_lar_query_m,dr_lar_m,Formula.satisfies_conj_iff,st_params_sat_l,Formula.satisfies_exists_iff,
    lar_tc_sat_l,Formula.satisfies_subset_iff,Formula.satisfies_isTransitive_iff,st_sat_l φ hc,
    Definitional.Term.eval_weaken]
  refine ⟨fun i => (image_member_l e inj full).mpr (params i),(image_subset_iff_l e inj full).mpr sub,
    e S,tc',e Q,la,image_transitive_l e full tq,?_⟩
  have old := (st_image_l e inj full Q φ hc _).mp sat
  refine Eq.mp (congrArg (St_d (e Q) φ) ?_) old
  exact funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))

variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ Jp_min_d.signed_l {φ : Formula 1 4} (hc : φ.FreeClosed) {ω A S B T a c Y}
    (space : Baire_d I ω B) (finite : Fseq_space_d I ω ω T)
    (sub : M.MemberSubset A B) (seed : Lar_tc_d A B S)
    (least : Jp_min_d I φ ω S B T a c) (present : Jp_d I φ S B a c Y)
    {p x} (sign : Jp_sign_d p x Y) :
    ∃ Q, M.TransitiveSet Q ∧ St_d Q (jp_signed_m φ p) (Fin.cases A (Fin.cases B (Fin.cases a (fun _ => x)))) := by
  haveₛ⟨E,V,P,F,t,X,η,K,D,H,W,base,_,check⟩ := least.check_l hZF hc space finite present
  let v : Fin 16 → M.Domain := [ω,S,T,c,Y,E,V,P,F,t,X,η,K,D,H,W].get
  let z : Fin 4 → M.Domain := Fin.cases A (Fin.cases B (Fin.cases a (fun _ => x)))
  let ρ : Env M 20 := ⟨Fin.addCases (m := 16) (n := 4) (motive := fun _ => M.Domain) v z,fun _ => a⟩
  obtain ⟨U,cover⟩ := kp_finite_cover_l (ZF.modelsKP hZF) (List.ofFn ρ.bound)
  obtain ⟨Q,tc⟩ := ZF.tc_exists_l I hZF U
  have inside i := tc.1 U tc.2.1 (ρ.bound i) (cover _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).2
  have shape := (rf_lar_seed0_iff_l (ZF.modelsKP hZF) (space.1.transitive (ZF.modelsKP hZF))
    (fun r hr => fn0_of_function_l (ZF.modelsKP hZF) ((space.2 r).mp hr)) (lar_baire_ne_l hZF space) sub).mpr seed
  refine ⟨Q,tc.1,(st_exists_block_l (n := 16) (jp_matrix_m φ p) z).mpr ⟨v,?_⟩⟩
  exact (st_delta_l tc.1 ⟨U,tc.2.1⟩ _ (jp_matrix_m_freeClosed φ p hc) (jp_matrix_delta_l φ p) ρ inside).mpr
    ((jp_matrix_read_l (ZF.modelsKP hZF) φ p hc ρ).mpr
      ⟨(omega0_iff_l (ZF.models_kpi_l hZF) space.1).mpr rfl,shape,base,check,sign⟩)

/- 查询的四个实参依次为配对名的值、ω、固定参数和对局。 -/
variable (hKP : M.Models KP) (φ : Formula 1 4) (p : Bool) (hc : φ.FreeClosed) in
set_predicate Dq_signed_d / dq_signed_m (K ω a x) bound in M
    using hKP,hKP.1,(jp_signed_closed_l hc p) satisfies dq_signed_read_l :=
  ⟪∃ A B, kpair_sat_l(K, A, B) ∧ Fn0_d(ω, ω, a) ∧ Fn0_d(ω, ω, x) ∧
    dr_lar_sat_l(A, B, rowₛ[a,x])⟫

theoremₛ dq_signed_closed_l {φ} (hc : φ.FreeClosed) (p) : (dq_signed_m φ p).FreeClosed := by
  balance [dq_signed_m_freeClosed]

theoremₛ dq_signed_sat_l (hKP : M.Models KP) {φ} (hc : φ.FreeClosed) (p) (ρ : Env M 4) :
    Formula.satisfies ρ (dq_signed_m φ p) ↔
      Dq_signed_d φ p (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) :=
  dq_signed_read_l hKP φ p hc ρ

/-- 一个最小坏码同时给出所有对局实数上的二择一见证。 -/
theoremₛ Dm_min_d.signed_queries_l {φ : Formula 1 4} (hc : φ.FreeClosed) {ω K a c}
    (hw : M.IsOmega ω) (least : Dm_min_d hZF φ K a c) :
    ∃ A B, KPair_d M K A B ∧ ∀ x, M.mem x B →
      Dq_signed_d φ true K ω a x ∨ Dq_signed_d φ false K ω a x := by
  obtain ⟨A,B,pair,sub,S,tc,u,b,a₀,c₀,eu,eb,ea,_,ha,w,U,T,space,seed,finite,minimum⟩ := least
  let D := la_model_l S (ZF.models_kpi_l hZF)
  have hD : D.Models ZF := la_model_zf_l S hZF tc.1
  have inj : Function.Injective (Subtype.val : D.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have full := la_full_l S (ZF.models_kpi_l hZF) tc.1
  have ew : w.val = ω := (image_omega_kp_l Subtype.val inj full hD (ZF.modelsKP hZF) space.1).eq_l hZF.1 hw
  have real (v : D.Domain) (hv : D.mem v b) : Fn0_d ω ω v.val := by
    have old := fn0_of_function_l (ZF.modelsKP hD) ((space.2 v).mp hv)
    rw [← ew]
    transferₛ from old via [delta0_image_l (M := D) (N := M) Subtype.val inj full] using [hD.1,hZF.1] reading fn0_sat_l
  have inside : D.MemberSubset u b := fun y hy =>
    show M.mem y.val b.val from eb.symm ▸ sub y.val (eu ▸ (show M.mem y.val u.val from hy))
  obtain ⟨Y,present,_⟩ := minimum.1
  refine ⟨A,B,pair,?_⟩
  intro x hx
  let r : D.Domain := ⟨x,la_transitive_l S (ZF.models_kpi_l hZF) tc.1 b.property (eb.symm ▸ hx)⟩
  have hr : D.mem r b := show M.mem x b.val from eb.symm ▸ hx
  have make p (sign : Jp_sign_d p r Y) : Dq_signed_d φ p K ω a x := by
    obtain ⟨Q,tq,sat⟩ := minimum.signed_l hD hc space finite inside seed present sign
    have moved := (st_image_l (M := D) (N := M) Subtype.val inj full Q _ (jp_signed_closed_l hc p) _).mp sat
    refine ⟨A,B,pair,ea ▸ real a₀ ha,real r hr,?_,sub,S,tc,Q.val,Q.property,
      image_transitive_l (M := D) (N := M) Subtype.val full tq,?_⟩
    · exact Fin.cases (show M.mem a B from by simpa only [ea,eb] using (show M.mem a₀.val b.val from ha))
        (Fin.cases hx (fun i => Fin.elim0 i))
    · refine Eq.mp (congrArg (St_d Q.val (jp_signed_m φ p)) ?_) moved
      rowₛ
  classical
  by_cases h : D.mem r Y
  · exact .inl (make true h)
  · exact .inr (make false h)

/-- 上传到真实背景的断言保留固定谓词及同一个对局点。 -/
noncomputable def Lq_signed_d (φ : Formula 1 4) (p : Bool) (ω A a x : M.Domain) : Prop :=
  ∃ B, Baire_d I ω B ∧ Dr_lar_truth_d A B (jp_signed_m φ p) (Fin.cases a (fun _ => x))

/-- 传递见证中的 Δ₀ 证书直接给出背景里同一个最小坏收益。
真实数族已固定，策略的规范编号也在矩阵中一并核验。 -/
theoremₛ Lq_signed_d.native_l {φ : Formula 1 4} (hc : φ.FreeClosed) {p ω A a x}
    (query : Lq_signed_d hZF φ p ω A a x) :
    ∃ B S T c Y, Lar_seed_d hZF ω A B S ∧ Fseq_space_d I ω ω T ∧
      Jp_d I φ S B a c Y ∧ Jp_min_d I φ ω S B T a c ∧ ¬ Det_d I ω B T Y ∧ Jp_sign_d p x Y := by
  obtain ⟨B,space,_,sub,S,tc,Q,_,tq,sat⟩ := query
  let z : Fin 4 → M.Domain := Fin.cases A (Fin.cases B (Fin.cases a (fun _ => x)))
  obtain ⟨v,block⟩ := (st_exists_block_l (n := 16) (jp_matrix_m φ p) z).mp sat
  let ρ : Env M 20 := ⟨Fin.addCases (m := 16) (n := 4) (motive := fun _ => M.Domain) v z,fun _ => a⟩
  have inside i : M.mem (ρ.bound i) Q := by
    obtain ⟨_,η,h,_⟩ := block
    exact (congrArg (fun y => M.mem y Q) (h i)).mp (η.bound i).property
  have raw := (st_delta_l tq ⟨_,inside 0⟩ _ (jp_matrix_m_freeClosed φ p hc) (jp_matrix_delta_l φ p) ρ inside).mp block
  have data := (jp_matrix_read_l (ZF.modelsKP hZF) φ p hc ρ).mp raw
  change Jp_matrix_d φ p (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)
    (v 9) (v 10) (v 11) (v 12) (v 13) (v 14) (v 15) A B a x at data
  obtain ⟨clock,shape,base,check,sign⟩ := data
  have ew := (omega0_iff_l (ZF.models_kpi_l hZF) space.1).mp clock
  rw [ew] at shape base check
  have seed := (rf_lar_seed0_iff_l (ZF.modelsKP hZF) (space.1.transitive (ZF.modelsKP hZF))
    (fun r hr => fn0_of_function_l (ZF.modelsKP hZF) ((space.2 r).mp hr)) (lar_baire_ne_l hZF space) sub).mp shape
  have eq := lar_tc_unique_l hZF.1 seed tc
  obtain ⟨present,least,no⟩ := check.sound_l hZF space base
  exact ⟨B,S,v 2,v 3,v 4,⟨space,tc⟩,((gs_base_iff_l hZF space).mp base).1,eq ▸ present,eq ▸ least,no,sign⟩

theoremₛ Lq_signed_d.sign_l {φ : Formula 1 4} (hc : φ.FreeClosed) {p ω A a x B S T c Y}
    (query : Lq_signed_d hZF φ p ω A a x) (seed : Lar_seed_d hZF ω A B S)
    (finite : Fseq_space_d I ω ω T) (present : Jp_d I φ S B a c Y)
    (least : Jp_min_d I φ ω S B T a c) : Jp_sign_d p x Y := by
  obtain ⟨B',_,_,_,_,seed',finite',present',least',_,sign⟩ := query.native_l hZF hc
  have eq := baire_unique_l I hZF.1 seed'.1 seed.1
  subst B'
  exact (least'.same_payoff_l hZF seed'.2 seed.2 finite' finite least present' present).2 ▸ sign

theoremₛ Lq_signed_d.disjoint_l {φ : Formula 1 4} (hc : φ.FreeClosed) {ω A a x}
    (yes : Lq_signed_d hZF φ true ω A a x) (no : Lq_signed_d hZF φ false ω A a x) : False := by
  obtain ⟨_,_,_,_,_,seed,finite,present,least,_,member⟩ := yes.native_l hZF hc
  exact (no.sign_l hZF hc seed finite present least) member

end YesMetaZFC.SetTheory.InnerModel.Relative
