import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawCoherence
import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
import YesMetaZFC.SetTheory.CumulativeRelativeRestriction
import YesMetaZFC.SetTheory.LargeCardinal.Extender.StrengthAgreement

/-! # 下降递归的前驱一致性

两张图同时保留原支撑秩段、像支撑秩段和支撑端点。严格递增的支撑使
较早的一致性经过下一步继续成立；有限幂的一致性直接由这些实际秩段推出。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

structure Pn_agree_d (X Y π N Z σ ρ φ : M.Domain) : Prop where
  source_left : M.TransitiveSet X
  target_left : M.TransitiveSet Y
  source_right : M.TransitiveSet N
  target_right : M.TransitiveSet Z
  source_limit : M.IsLimitOrdinal ρ
  target_limit : M.IsLimitOrdinal φ
  source_rank : ∃ W, M.mem W X ∧ M.mem W N ∧ Vr_d X ρ W ∧ Vr_d N ρ W ∧
    ∀ x y, M.mem x W → (Rd_entry_d x y π ↔ Rd_entry_d x y σ)
  target_rank : ∃ V, M.mem V Y ∧ M.mem V Z ∧ Vr_d Y φ V ∧ Vr_d Z φ V
  left_end : Rd_entry_d ρ φ π
  right_end : Rd_entry_d ρ φ σ

variable (hZF : M.Models ZF)
include hZF

/-- 较高共同秩段将较早支撑处的秩段和包含关系搬运到新模型。 -/
private theoremₛ vr_transfer_l {A B L C α W}
    (hA : M.TransitiveSet A) (hB : M.TransitiveSet B)
    (limit : M.IsLimitOrdinal L) (hα : M.mem α L) (hC : M.mem C A) (hC' : M.mem C B)
    (ca : Vr_d A L C) (cb : Vr_d B L C) (hW : M.mem W A) (wa : Vr_d A α W) :
    M.mem W B ∧ Vr_d B α W ∧ M.MemberSubset W C := by
  obtain ⟨hw, rank⟩ := ca.rank_l hZF hA hC limit (ca.ordinal_subset_l hZF hA hC α hα) hW wa
  exact ⟨hB C hC' W hw, cb.of_rank_l hB hC' hw rank, ca.transitive_l hA hC W hw⟩

/-- 同一共同秩段在两侧模型中导出其对秩段自身的有限幂一致性及两侧模型间的一致性。 -/
private theoremₛ rank_ea_agree_l {ω κ K K₀ X R N R₀ L W}
    (s : Ep_source_d (kp_pair_l (ZF.modelsKP hZF)) ω κ K X R)
    (s' : Ep_source_d (kp_pair_l (ZF.modelsKP hZF)) ω κ K₀ N R₀)
    (hX : M.TransitiveSet X) (hL : M.IsLimitOrdinal L) (hκ : M.mem κ L)
    (wX : M.mem W X) (wN : M.mem W N) (vX : Vr_d X L W) (vN : Vr_d N L W) :
    Ea_agree_d ω κ W X ∧ Ea_agree_d ω κ X N := by
  have hκW := vX.ordinal_subset_l hZF hX wX κ hκ
  have left := s.rank_agree_l hZF wX vX hL hκW
  have right := s'.rank_agree_l hZF wN vN hL hκW
  exact ⟨left, fun n D A hn hd sub => (left n D A hn hd sub).symm.trans (right n D A hn hd sub)⟩

/-- 相邻步提供的同一实际秩段，可传给每一个严格较早的前驱。 -/
theoremₛ Pn_agree_d.trans_l {X Y π N Z σ D P τ ρ φ μ ψ}
    (a : Pn_agree_d X Y π N Z σ ρ φ) (b : Pn_agree_d N Z σ D P τ μ ψ)
    (hρ : M.mem ρ μ) (hφ : M.mem φ ψ) : Pn_agree_d X Y π D P τ ρ φ := by
  obtain_dep ⟨W, wx, wn, xw, nw, maps⟩ := a.source_rank
  obtain_dep ⟨U, un, ud, nu, du, maps'⟩ := b.source_rank
  obtain_dep ⟨wd, dw, wu⟩ := vr_transfer_l hZF a.source_right b.source_right b.source_limit hρ un ud nu du wn nw
  obtain_dep ⟨V, vy, vz, yv, zv⟩ := a.target_rank
  obtain_dep ⟨C, cz, cp, zc, pc⟩ := b.target_rank
  obtain_dep ⟨vp, pv, _⟩ := vr_transfer_l hZF a.target_right b.target_right b.target_limit hφ cz cp zc pc vz zv
  exact_pack ⟨a.source_left, a.target_left, b.source_right, b.target_right, a.source_limit, a.target_limit,
    ⟨W, wx, wd, xw, dw, fun x y hx => (maps x y hx).trans (maps' x y (wu x hx))⟩,
    ⟨V, vy, vp, yv, pv⟩, a.left_end,
    (maps' ρ φ (nu.ordinal_subset_l hZF b.source_left un ρ hρ)).mp a.right_end⟩

/-- 复制需要的两个有限幂前提均从前驱的实际共同秩段读取。 -/
theoremₛ Pn_agree_d.copy_l {ω κ κ' K K' K₀ K₁ X R Y S π N R₀ Z R₁ σ ρ φ}
    (a)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP hZF)) ω κ K X R) (owner : Ep_source_d (kp_pair_l (ZF.modelsKP hZF)) ω κ K₀ N R₀)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP hZF)) ω κ' K' Y S) (target' : Ep_source_d (kp_pair_l (ZF.modelsKP hZF)) ω κ' K₁ Z R₁)
    (hκ : M.mem κ ρ) (hκ' : M.mem κ' φ) :
    Ea_agree_d ω κ X N ∧ Ea_agree_d ω κ' Y Z ∧ Ea_maps_d ω κ X π σ := by
  obtain_dep ⟨W, wx, wn, xw, nw, maps⟩ := a.source_rank
  obtain_dep ⟨left, agreeL⟩ := rank_ea_agree_l hZF source owner a.source_left a.source_limit hκ wx wn xw nw
  obtain_dep ⟨V, vy, vz, yv, zv⟩ := a.target_rank
  obtain_dep ⟨_, agreeR⟩ := rank_ea_agree_l hZF target target' a.target_left a.target_limit hκ' vy vz yv zv
  exact ⟨agreeL, agreeR, fun n D A B hn hd hA sub hAB => (maps A B ((left n D A hn hd sub).mpr hA)).mp hAB⟩

/-- 新的较高共同秩段保留每个较早支撑处的实际覆盖和缺失见证。 -/
theoremₛ Pn_agree_d.strength_l {X Y π N Z σ μ ψ A ρ}
    (a : Pn_agree_d X Y π N Z σ μ ψ) (hρ)
    (h : Es_strength_d A ρ X) : Es_strength_d A ρ N := by
  obtain_dep ⟨W, wx, wn, xw, nw, _⟩ := a.source_rank
  refine ⟨fun β hβ x hx sub => a.source_right W wn x ?_, ?_⟩
  · exact xw.subset_mem_l a.source_left wx
      (xw.ordinal_subset_l hZF a.source_left wx β (a.source_limit.1.transitive ρ hρ β hβ)) (h.1 β hβ x hx sub) sub
  · obtain_dep ⟨x, hx, sub, missing⟩ := h.2
    exact ⟨x, hx, sub, fun hxn => missing (a.source_left W wx x
      (nw.subset_mem_l a.source_right wn (nw.ordinal_subset_l hZF a.source_right wn ρ hρ) hxn sub))⟩

/-- 原树在临界点上的一致性排除临界点越过任何仍有缺失见证的较早支撑。 -/
theoremₛ ea_critical_bound_l {ω κ ρ K X R K' Y S}
    (source) (target : Ep_source_d (kp_pair_l (ZF.modelsKP hZF)) ω κ K' Y S)
    (agree : Ea_agree_d ω κ X Y) (hκ : M.IsOrdinal κ) (hρ : M.IsOrdinal ρ)
    (missing : ∃ x, M.mem x X ∧ M.MemberSubset x ρ ∧ ¬ M.mem x Y) : M.mem κ ρ := by
  obtain_dep ⟨x, hx, sub, no⟩ := missing
  have contra (hsub : M.MemberSubset ρ κ) : M.mem κ ρ :=
    (no (agree.subset_l.set_l hZF source target hx fun y hy => hsub y (sub y hy))).elim
  rcases hκ.trichotomy hZF.1 hρ (KP.difference_exists_d (ZF.modelsKP hZF))
    (KP.intersection_exists_d (ZF.modelsKP hZF) κ ρ) with eq | lt | gt
  · exact contra fun y hy => (eq y).mpr hy
  · exact lt
  · exact contra fun y hy => hκ.transitive ρ gt y hy

end YesMetaZFC.SetTheory.LargeCardinal
