import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreDescentReflection
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverLongFloor

/-! # 两张长扩张中的同一个下降见证

把函数列和坐标列一起拉入后一个壳。坐标逐点不变，比较矩阵的原像也不变。
所以拉回后的函数列同时见证原来的扩张和中间过渡的非良基性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ ν τ η ξ B j A Q U S P E F X N p L D V G H f α β r s T W₀ T₀ W₁ : M.Domain}
  {Φ Ψ : List Lr_formula} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ) (wm : M.mem ω μ)
  (hd : M.IsHartogsNumber I δ μ) (bad : Dj_failure_d k ω μ τ X)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : K.Domain → M.Domain)
local_alias "v" => (⟨κ,dj_core_ordinal_l Z κ g.limit.1⟩ : K.Domain)
local_alias "a" => (⟨η,dj_core_ordinal_l Z η g.height⟩ : K.Domain)

namespace Dj_transition_d
variable (h : Dj_reduction_d Z hw hd.1 bad.ordinal μ ν ξ N p L D V G P H F Ψ)
  (q : Dj_transition_d k ω κ ν η ξ B j N p S G E H U f)
  (jr : M.IsRestrictionOf I r j E) (fs : M.IsRestrictionOf I s f E)
include hw hd bad g h q jr fs

theoremₛ pull_chain_l {R R'}
    (ww : Rd_entry_d W₀ W₁ p) (tt : Rd_entry_d T₀ T p) (rr : Rd_entry_d R' R p)
    (ba : Rd_entry_d β α p) (fn : Fn0_d ω R W₁)
    (chain : Dj_long_chain_d k ω κ r δ α W₁ T) :
    Dj_long_chain_d k ω κ r δ β W₀ T₀ ∧ Dj_long_chain_d k ω κ s ν β W₀ T₀ := by
  have m := h.toLr_map_d
  obtain_dep ⟨_,_,_,_,_,tr,src,dst,map,_⟩ := m.graph
  have kk := q.point κ (g.toLr_map_d.src_l g.move)
  have wn : M.MemberSubset ω ν := hw.subset_limitOrdinal k h.limit
  have ww' := (map.function_l Z hw m.trans tr src dst (m.omega_l Z hw) rr ww).mpr fn
  have tn := (map.function_l Z hw m.trans tr src dst (m.omega_l Z hw) h.move tt).mpr chain.1
  have seed i x (ix : Rd_entry_d i x T₀) : Rd_entry_d i x T :=
    (m.entry_l Z hw (h.fixed i (wn i (tn.bound_l ix).1)) (h.fixed x (tn.bound_l ix).2) tt).mp ix
  have row i a (ia : Rd_entry_d i a W₀) : ∃ b, Rd_entry_d a b p ∧ Rd_entry_d i b W₁ := by
    obtain_dep ⟨b,ab⟩ := m.value_l (m.trans R' (m.src_l rr) a (ww'.bound_l ia).2)
    exact ⟨b,ab,(m.entry_l Z hw (h.fixed i (wn i (ww'.bound_l ia).1)) ab ww).mp ia⟩
  have read i a (ia : Rd_entry_d i a W₀) : Dj_core_d k ω a ∧ Fn0_d κ β a := by
    obtain_dep ⟨b,ab,ib⟩ := row i a ia
    obtain ⟨cb,bf⟩ := chain.2.2.1 i b ib
    exact ⟨h.pull _ _ ab cb,(map.function_l Z hw m.trans tr src dst kk ba ab).mpr bf⟩
  have compare i l a b x y (il : M.SuccessorOf l i)
      (ia : Rd_entry_d i a W₀) (lb : Rd_entry_d l b W₀)
      (ix : Rd_entry_d i x T₀) (ly : Rd_entry_d l y T₀) :
      Dj_term_lt_d κ r b y a x ∧ Dj_term_lt_d κ s b y a x := by
    obtain_dep ⟨a',aa,ia'⟩ := row i a ia
    obtain_dep ⟨b',bb,lb'⟩ := row l b lb
    obtain_dep ⟨M₀,M₁,edge,hit,less⟩ :=
      chain.2.2.2 i l a' b' x y il ia' lb' (seed i x ix) (seed l y ly)
    obtain ⟨me,mj⟩ := (jr.2 M₀ M₁).mp edge
    have mn := g.subLevel M₀ (g.subPart M₀ me)
    obtain_dep ⟨M₂,nn,nf⟩ := q.map.1.2.2 M₀ mn
    obtain_dep ⟨z,mz⟩ := m.value_l nn
    have eq := g.toLr_map_d.unique_l (q.commute nf mz) mj
    subst z
    have hit' := (m.entry_l Z hw (h.fixed y (tn.bound_l ly).2) (h.fixed x (tn.bound_l ix).2) mz).mpr hit
    have small := dj_order_preimage_l Z hw m
      (fun u uk => q.point u (g.trans κ (g.toLr_map_d.src_l g.move) u uk)) ba kk aa bb
      (chain.2.2.1 i a' ia').2 (chain.2.2.1 l b' lb').2 less
    exact ⟨⟨M₀,M₁,edge,hit,small⟩,M₀,M₂,(fs.2 M₀ M₂).mpr ⟨me,nf⟩,hit',small⟩
  exact ⟨⟨tn.mono_target_l (hd.1.transitive ν h.upper),⟨R',ww'⟩,read,
      fun i l a b x y il ia lb ix ly => (compare i l a b x y il ia lb ix ly).1⟩,
    tn,⟨R',ww'⟩,read,fun i l a b x y il ia lb ix ly => (compare i l a b x y il ia lb ix ly).2⟩

end Dj_transition_d

end YesMetaZFC.SetTheory.InnerModel
