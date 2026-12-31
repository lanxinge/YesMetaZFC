import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Reindex

/-! # 所有序数上的新鲜长度恰为地面共尾度为 ω 的序数 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
variable {I : kpair_convention_l.Interpretation M} {ω J F B R κ X C p : M.Domain}

/-- 若存在最后一位，先读出它之前的整段，再决定该位，就决定了整幅图。 -/
theoremₛ Lv_fresh_d.limit_l (z : M.Models ZF) (o : M.IsOrdinal κ) (h : Lv_fresh_d M B κ X C p) :
    M.IsLimitOrdinal κ := by
  obtain ⟨row, old, new⟩ := h
  refine ⟨o, ?_, ?_⟩
  · apply Classical.byContradiction
    intro empty
    exact new p row.1 (sub_refl_l _) fun i m => (empty ⟨i, m⟩).elim
  · intro a m
    apply Classical.byContradiction
    intro last
    obtain ⟨Q, q, l, dec⟩ := old a m p row.1 (sub_refl_l _)
    obtain ⟨T, t, u, x, digit⟩ := (row.2.2 Q q l).2.2.1 a m
    apply new T t (sub_trans_l u l)
    intro i n
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) (o.mem n) (o.mem m) with rfl | ia | ai
    · exact ⟨x, digit⟩
    · exact (dec i ia).imp fun y g => row.down q t u g
    · exact (last ⟨i, n, ai⟩).elim

/-- 只要非零极限序数没有可数共尾集，任意可数多个真前缀都包含在某个真前缀内。 -/
theoremₛ batches_of_not_cofinal_l (z : M.Models ZF) (o : M.IsOmega ω)
    (lim : M.IsLimitOrdinal κ) (n : ¬ M.IsCofinality I ω κ) : Lc_batches_d I ω κ := by
  intro V sub count
  apply Classical.byContradiction
  intro miss
  apply n
  apply (ZF.cf_omega_countable_l I z o).mpr
  refine ⟨V, ⟨lim, sub, ?_⟩, count⟩
  intro i
  constructor
  · intro m
    apply Classical.byContradiction
    intro bounded
    apply miss
    refine ⟨i, m, ?_⟩
    intro a u
    exact (ord_cases_l lim.1 (sub a u) m).resolve_right fun h => bounded ⟨a, u, h⟩
  · rintro ⟨a, u, l⟩
    exact lim.1.transitive a (sub a u) i l

namespace View
variable (L : View I ω J F B)
include L

/-- 用地面的共尾列重新编号。每个正条件都能见证下界。 -/
theoremₛ cofinal_branch_l (m : M.mem p B) (cf : M.IsCofinality I ω κ) :
    ∃ Y, Lv_fresh_d M B κ ω Y p := by
  obtain ⟨r, fn, onto, bounded⟩ := cofinal_index_l L.zf L.nat_l cf
  obtain ⟨C, h⟩ := L.branch_l m
  obtain ⟨_, seq⟩ := cf.hasCofinalSequence
  exact h.reindex_l L.zf fn onto bounded seq.isLimitOrdinal.1

theoremₛ length_iff_l (ord : M.IsOrdinal κ) :
    Lv_spectrum_d M B κ ↔ M.IsCofinality I ω κ := by
  constructor
  · rintro ⟨X, C, P, _, h⟩
    have lim := h.limit_l L.zf ord
    exact Classical.byContradiction fun n =>
      L.no_gap_l (batches_of_not_cofinal_l L.zf L.nat_l lim n) lim.2.2 h
  · intro cf
    obtain ⟨Y, y⟩ := L.cofinal_branch_l L.full_l cf
    exact ⟨ω, Y, F, L.ord, y⟩

/-- 适用于奇异基数及所有地面序数。共尾度始终在地模型计算。 -/
theoremₛ generic_length_l {U} (O : Lv_order_d M B R) (G : Generic_d M B R B U)
    (ord : M.IsOrdinal κ) :
    InGeneric_l L.zf (O.cond_l L.zf) G κ ↔ M.IsCofinality I ω κ := by
  rw [generic_iff_l L.zf O G ord]
  constructor
  · rintro ⟨X, C, p, x, _, h⟩
    exact (L.length_iff_l ord).mp ⟨X, C, p, x, h⟩
  · intro cf
    obtain ⟨p, h⟩ := G.inhabited
    obtain ⟨Y, y⟩ := L.cofinal_branch_l (G.proper _ h).1 cf
    exact ⟨ω, Y, p, L.ord, h, y⟩

end View

/-- 判据只使用地面共尾度，不要求扩张保持共尾度。 -/
theoremₛ Lv_site_d.generic_length_l (Z : M.Models ZFC) (site : Lv_site_d I ω J F B R)
    {U} (G : Generic_d M B R B U) (ord : M.IsOrdinal κ) :
    let z := ZFC.models_zf_l Z
    InGeneric_l z (site.order_l.cond_l z) G κ ↔ M.IsCofinality I ω κ :=
  (site.site_l Z).generic_length_l site.order_l G ord

end YesMetaZFC.Model.Forcing.Internal.Laver
