import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredRankBelow
import YesMetaZFC.SetTheory.InnerModel.Relative.BasisQuery
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.TwinTreeOutward
open scoped YesMetaZFC.Tactic.Slim

/-! # 双向查询给出一对对所有 Woodin 坐标同时有效的树

在真实返回秩层中使用整列 Woodin。构造与上传查询树之后，
才选择要测试的坐标。这里的坐标是模型的 ω 中的任意元素。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 每个坐标以下的坍缩都迫使这两棵树覆盖实数。 -/
noncomputable def Tc_all_d (J : kpair_convention_l.Interpretation M) (ω η Y F T S : M.Domain) : Prop :=
  ∀ i δ α, M.PairMember J i δ η → M.MemberSubset α δ → Tc_forced_d J ω α Y F T S

/-- 互斥性只在地面使用。两个投影对实际收益给出相反答案。 -/
noncomputable def Tc_set_d (J : kpair_convention_l.Interpretation M) (ω η B X : M.Domain) : Prop :=
  M.MemberSubset X B ∧ ∃ Γ Y F T S, Tc_trees_d J ω Γ Y F T S ∧
    (∀ x, Tp_projection_d J ω ω Y F T x → M.mem x X) ∧
    (∀ x, Tp_projection_d J ω ω Y F S x → ¬ M.mem x X) ∧ Tc_all_d J ω η Y F T S

/-- 保留共同字母表的秩界，供测度池的工作复制使用。 -/
noncomputable def Tc_low_d (J : kpair_convention_l.Interpretation M) (ω η κ B X : M.Domain) : Prop :=
  M.MemberSubset X B ∧ ∃ Γ Y F T S, Tc_trees_d J ω Γ Y F T S ∧
    (∀ V, V_d J κ V → M.mem Γ V) ∧
    (∀ x, Tp_projection_d J ω ω Y F T x → M.mem x X) ∧
    (∀ x, Tp_projection_d J ω ω Y F S x → ¬ M.mem x X) ∧ Tc_all_d J ω η Y F T S

theoremₛ Tc_low_d.set_l {ω η κ B X} (h : Tc_low_d I ω η κ B X) : Tc_set_d I ω η B X := by
  obtain ⟨sub,Γ,Y,F,T,S,tree,_,h⟩ := h
  exact ⟨sub,Γ,Y,F,T,S,tree,h⟩

theoremₛ Tc_all_d.ground_l {ω η Γ Y F T S} (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω η)
    (trees : Tc_trees_d I ω Γ Y F T S) (test : Tc_all_d I ω η Y F T S) :
    Td_cover_d I ω ω Y F T Y F S ∧
      (Tp_win_d Z true true ω ω Y F T ∨ Tp_win_d Z false false ω ω Y F S) := by
  obtain ⟨i,_,hi⟩ := hw.1.1
  obtain ⟨δ,row⟩ := (seq.domain i).mp hi
  have hd := seq.woodin i δ row
  obtain ⟨w,V,h,above,_,_,rank,_⟩ := hd
  have inside := ZF.v_ordinal_mem_l I Z rank ((h.eq_l Z.1 hw) ▸ above)
  exact (test i δ δ row (fun _ hx => hx)).ground_l hZFC hw (seq.woodin i δ row) rank inside trees

/-- 给定两张符号正确的树，双树博弈的赢家即给出通常的整数博弈策略。
    这里只用一次坍缩所得的地面覆盖和赢家。 -/
theoremₛ Tc_trees_d.det_l {ω B X H Γ Y F T S}
    (base : Baire_d I ω B) (finite : Fseq_space_d I ω ω H)
    (trees : Tc_trees_d I ω Γ Y F T S)
    (yes : ∀ x, Tp_projection_d I ω ω Y F T x → M.mem x X)
    (no : ∀ x, Tp_projection_d I ω ω Y F S x → ¬ M.mem x X)
    (result : Td_cover_d I ω ω Y F T Y F S ∧
      (Tp_win_d Z true true ω ω Y F T ∨ Tp_win_d Z false false ω ω Y F S)) :
    Det_d I ω B H X := by
  have hw := base.1
  have truth x (fx : M.IsSetFunctionFromTo I x ω ω) : Tp_projection_d I ω ω Y F T x ↔ M.mem x X :=
    ⟨yes x,fun h => (result.1 x fx).elim id fun hn => (no x hn h).elim⟩
  obtain ⟨p,T₀,_,D,W,σ,winner⟩ := td_winner_l Z hw (ZFC.dc_l I hZFC hw)
    trees.letters trees.sequences trees.pos trees.letters trees.sequences trees.neg
    (fun x y n => no x n (yes x y)) result.2
  have eB : D = B := Z.1.eq_of_same_members _ _ fun x => (winner.runs x).trans (base.2 x).symm
  have eH : T₀ = H := Z.1.eq_of_same_members _ _ fun s => (winner.finite s).trans (finite s).symm
  subst D T₀
  have agrees x (hx : M.mem x B) : M.mem x W ↔ M.mem x X :=
    (winner.payoff x).trans ((and_iff_right hx).trans (truth x ((base.2 x).mp hx)))
  have gm := cg_win_gm_l Z winner.turns winner.win
  have win : Gm_win_d I p ω B H X σ := by
    refine ⟨gm.1,fun x hx follows => ?_⟩
    have result := gm.2 x hx follows
    cases p with
    | false => exact fun hxX => result ((agrees x hx).mpr hxX)
    | true => exact (agrees x hx).mp result
  cases p with
  | false => exact Or.inr ⟨σ,win⟩
  | true => exact Or.inl ⟨σ,win⟩

/-- 地面的统一见证足以生成双树。不对新实数预设任何查询正确性。 -/
theoremₛ nm_du_trees_l {ω η κ B A a} (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω η)
    (bound : M.IsSetFunctionFromTo I η ω κ) (meas : Measurable_d I κ)
    (ub : Rp_regular_d Z ω η B A)
    {ψ : Bool → Formula 1 4} (hc : ∀ p, (ψ p).FreeClosed)
    (ha : M.mem a B) (total : Du_total_d ψ A B a) :
    ∃ Γ Y F T S, Tc_trees_d I ω Γ Y F T S ∧
      (∀ V, V_d I κ V → M.mem Γ V) ∧
      (∀ x, Tp_projection_d I ω ω Y F T x → Dr_lar_truth_d A B (ψ true) (Fin.cases a (fun _ => x))) ∧
      (∀ x, Tp_projection_d I ω ω Y F S x → Dr_lar_truth_d A B (ψ false) (Fin.cases a (fun _ => x))) ∧
      Tc_all_d I ω η Y F T S := by
  have all := Du_total_d.collect_l Z hc ub.sub ha ha total
  have raw := nm_lar_witness_rank_l hZFC hw seq bound meas ub (n := 2) (φ := du_all_m ψ)
      (du_all_closed_l hc) all
  obtain ⟨θ,lt,b,V,W,rank,model,cert,clock,w,d,μ,U,P,R,σ,o,x,ew,ed,eu,ex,_,nativeSeq,fa,
    prod,name,ready,empty,packed⟩ := raw.below_l hZFC (du_all_closed_l hc) meas
  obtain ⟨t,checks,force⟩ := packed
  let N := smdl_structure_l I (R := W) model.1.2.1
  let native := ZFC.models_zf_l (cert.native_l I Z clock)
  have ex₀ : (x 0).val = a := ex 0
  have wt : M.IsOmega w.val := ew.symm ▸ hw
  have baire : Baire_d I w.val B := ew.symm ▸ ub.baire
  have hx := fn0_of_function_l (ZF.modelsKP Z) ((ub.baire.2 _).mp ha)
  have real : Fn0_d w w (x 0) := (smem_fn0_l I Z.1 model (v_transitive_l I rank) _ _ _).mpr
    (ew.symm ▸ ex₀.symm ▸ hx)
  let ρ : Env N 3 := ⟨[σ,t 0,t 1].get,fun _ => σ⟩
  have er : (⟨Fin.cases σ t,fun _ => σ⟩ : Env N 3) = ρ := by
    rw [show ρ = (⟨[σ,t 0,t 1].get,fun _ => σ⟩ : Env N 3) from rfl,Env.mk.injEq]
    exact ⟨by rowₛ,rfl⟩
  rw [er] at force
  have asserted : Forces_d N P R P (qs_goal_m (.dual ψ)) ρ o := force
  obtain ⟨Γ,Y,F,T,S,trees,low,yes,no,cover⟩ := qs_trees_l hZFC (φ := .dual ψ) hc model (v_transitive_l I rank)
    rank w wt (ew.symm ▸ cert) fa prod name baire (eu.symm ▸ ub.sub) ready real empty (checks 0) (checks 1) asserted nativeSeq
  have read (p : Bool) (y) (h : Lq_answer_d Z (.dual ψ) p w.val U.val (x 0).val y) :
      Dr_lar_truth_d A B (ψ p) (Fin.cases a (fun _ => y)) := by
    obtain ⟨D,hD,dr⟩ := h
    have eq := baire_unique_l I Z.1 hD baire
    subst D
    rw [qs_point_m,eu,ex₀] at dr
    exact dr
  rw [ew] at trees
  have small W' (r : V_d I κ W') := low κ W' r (meas.regular_l I Z).isLimitOrdinal
    (ZF.v_mem_l I Z rank r lt)
  refine ⟨Γ,Y,F,T,S,trees,small,fun y h => read true y (yes y (ew.symm ▸ h)),
    fun y h => read false y (no y (ew.symm ▸ h)),?_⟩
  -- 用序列图的函数性识别任意该坐标的实际值。
  intro i δ α edge sub
  have hi : M.mem i w.val := ew.symm ▸ bound.input_mem_of_pairMember edge
  obtain ⟨j,hj,rfl⟩ := (smem_full_l I model (v_transitive_l I rank) w i).mp hi
  obtain ⟨k,row⟩ := (nativeSeq.domain j).mp hj
  have inj : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ h => Subtype.ext h
  have entry := (image_entry_iff_l (M := N) (N := M) Subtype.val inj (smem_full_l I model (v_transitive_l I rank))
    (KP.exists_pair (ZF.modelsKP native)) Z.1 j k d).mp row
  have eq : k.val = δ := bound.1.2 j.val k.val δ (ed ▸ entry) edge
  obtain ⟨v,_,hv,above,_,strong,_,_⟩ := seq.woodin j.val δ edge
  have card : M.IsUncountableCardinal I ω δ := ⟨strong.1,hv.eq_l Z.1 hw ▸ above⟩
  have tested := cover k α ⟨j,row⟩ (ew.symm ▸ eq.symm ▸ card) (eq.symm ▸ sub)
  exact ew ▸ tested

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 双向见证刻画的收益具有共同的坍缩覆盖树。 -/
theoremₛ nm_du_set_l {ω η κ B A a X} (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω η)
    (bound : M.IsSetFunctionFromTo I η ω κ) (meas : Measurable_d I κ)
    (ub : Rp_regular_d Z ω η B A)
    {ψ : Bool → Formula 1 4} (hc : ∀ p, (ψ p).FreeClosed) (ha : M.mem a B)
    (sub : M.MemberSubset X B)
    (query : ∀ x, M.mem x B → ∀ p, Dr_lar_truth_d A B (ψ p) (Fin.cases a (fun _ => x)) ↔ Jp_sign_d p x X) :
    Tc_low_d I ω η κ B X := by
  have total : Du_total_d ψ A B a := by
    intro x hx
    exact (Classical.em (M.mem x X)).imp (query x hx true).mpr (query x hx false).mpr
  obtain ⟨Γ,Y,F,T,S,trees,low,yes,no,cover⟩ := nm_du_trees_l hZFC hw seq bound meas ub hc ha total
  exact ⟨sub,Γ,Y,F,T,S,trees,low,fun x p => (query x ((yes x p).1 1) true).mp (yes x p),
    fun x p => (query x ((no x p).1 1) false).mp (no x p),cover⟩

/-- 传递见证选取。新集合、新见证均仍属于同一个 L(A,ℝ)，
新集合另有一对在给定 Woodin 列的全部坐标以下同时有效的树。 -/
theoremₛ nm_basis_l {ω η κ B A S} (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω η)
    (bound : M.IsSetFunctionFromTo I η ω κ) (meas : Measurable_d I κ)
    (ub : Rp_regular_d Z ω η B A) (seed : Lar_tc_d A B S)
    {θ : Formula 1 3} (hc : θ.FreeClosed) {X R} (hx : La_d S X) (hr : La_d S R)
    (h : Bg_witness_d θ A B X R) :
    ∃ X' R', La_d S X' ∧ La_d S R' ∧ Bg_witness_d θ A B X' R' ∧ Tc_low_d I ω η κ B X' := by
  obtain ⟨a,Y,Q,ha,hy,hq,witness,both⟩ := bg_dual_l Z ⟨ub.baire,seed⟩ ub.sub hc hx hr h
  exact ⟨Y,Q,hy,hq,witness,nm_du_set_l hZFC hw seq bound meas ub
    (ψ := bg_signed_m θ) (bg_signed_closed_l hc) ha witness.1 both⟩

theoremₛ Tc_set_d.det_l {ω η B X H} (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω η)
    (base : Baire_d I ω B) (finite : Fseq_space_d I ω ω H) (set : Tc_set_d I ω η B X) :
    Det_d I ω B H X := by
  obtain ⟨_,_,_,_,_,_,trees,yes,no,all⟩ := set
  exact trees.det_l hZFC base finite yes no (all.ground_l hZFC hw seq trees)

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 旧的最小坏收益查询也是局部见证选取的实例。用原有的有界证书
直接读出坏收益，避免假定任意外部策略已经属于并类。 -/
theoremₛ wd_regular_lar_ad_l {ω η κ B A} (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω η)
    (bound : M.IsSetFunctionFromTo I η ω κ) (meas : Measurable_d I κ) (reg : Rp_regular_d Z ω η B A) :
    (lar_model_l Z A).SatisfiesSentence Axioms.ad_axiom := by
  obtain ⟨S,tc⟩ := lar_tc_exists_l Z A B
  have seed : Lar_seed_d Z ω A B S := ⟨reg.baire,tc⟩
  rw [lar_model_eq_l Z seed]
  let D := la_model_l S (ZF.models_kpi_l Z)
  have hD := la_model_zf_l S Z tc.1
  let J := kp_pair_l (ZF.modelsKP hD)
  obtain ⟨w,u,b,s,_,eu,eb,_,native,self⟩ := lar_native_l Z seed
  have inside : D.MemberSubset u b := fun y hy =>
    show M.mem y.val b.val from eb.symm ▸ reg.sub y.val (eu ▸ (show M.mem y.val u.val from hy))
  obtain ⟨T,finite⟩ := ZF.fseq_space_exists_l J hD native.1.1 w
  refine (ad_axiom_sat_l (ZF.modelsKP hD)).mpr ⟨w,b,T,native.1,finite,fun Y sub => ?_⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨a,c,X,real,_,least,code,_⟩ := jp_min_payoff_l hD native inside ⟨Y,self Y⟩ sub bad
  have ha : M.mem a.val B := eb ▸ show M.mem a.val b.val from real
  let ψ := jp_signed_m lr_payoff_m
  have hc : ∀ p, (ψ p).FreeClosed := jp_signed_closed_l lr_payoff_closed_l
  have total : Du_total_d ψ A B a.val := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := (la_full_l S (ZF.models_kpi_l Z) tc.1 b x).mp (eb.symm ▸ hx)
    let t : Fin 2 → D.Domain := Fin.cases a (fun _ => y)
    have reals : ∀ i, M.mem (t i).val B := Fin.cases ha (fun _ => hx)
    have read p (hit : Jp_sign_d p y X) :
        Dr_lar_truth_d A B (ψ p) (Fin.cases a.val (fun _ => y.val)) := by
      have eq : (fun i => (t i).val) = Fin.cases a.val (fun _ => y.val) := by rowₛ
      rw [← eq]
      exact (dr_lar_inner_l Z tc reg.sub u b eu eb (hc p) t reals).mpr
        (least.signed_l hD lr_payoff_closed_l native.1 finite inside native.2 code hit)
    exact (Classical.em (D.mem y X)).imp (read true) (read false)
  obtain ⟨Γ,L,F,P,N,trees,_,yes,no,all⟩ := nm_du_trees_l hZFC hw seq bound meas reg hc ha total
  have cover := (all.ground_l hZFC hw seq trees).1
  obtain ⟨x,hx⟩ := lar_baire_ne_l Z reg.baire
  have ask : ∃ p, Lq_signed_d Z lr_payoff_m p ω A a.val x := by
    rcases cover x ((reg.baire.2 x).mp hx) with hit | miss
    · exact ⟨true,B,reg.baire,yes x hit⟩
    · exact ⟨false,B,reg.baire,no x miss⟩
  obtain ⟨p,query⟩ := ask
  obtain ⟨B',S',H,d,U,base,hist,defn,min,fail,_⟩ := query.native_l Z lr_payoff_closed_l
  have eq := baire_unique_l I Z.1 base.1 reg.baire
  subst B'
  have subset : M.MemberSubset U B := by
    obtain ⟨_,_,_,_,_,_,_,_,_,members⟩ := defn
    exact fun x hx => ((members x).mp hx).1
  have set : Tc_set_d I ω η B U := by
    refine ⟨subset,Γ,L,F,P,N,trees,?_,?_,all⟩
    · intro y hy
      exact Lq_signed_d.sign_l Z lr_payoff_closed_l (p := true) ⟨B,reg.baire,yes y hy⟩ base hist defn min
    · intro y hy
      exact Lq_signed_d.sign_l Z lr_payoff_closed_l (p := false) ⟨B,reg.baire,no y hy⟩ base hist defn min
  exact fail (set.det_l hZFC hw seq reg.baire hist)

end YesMetaZFC.SetTheory.LargeCardinal
