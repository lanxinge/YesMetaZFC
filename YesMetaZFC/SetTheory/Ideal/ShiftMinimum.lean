import YesMetaZFC.SetTheory.Ideal.ShiftGaps
import YesMetaZFC.SetTheory.Ord.GapReindex
import YesMetaZFC.SetTheory.FunctionImageBound

/-! # 尾段移位下的最小有限支撑

在正则不可数基数 κ 上固定 δ 以下的坐标。若一族有限支撑容许反拉，
最小支撑就只会用到 δ 以后的前 ω 个坐标。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
  (Z : M.Models ZF) {ω κ δ i R p a b f : M.Domain}
local_alias "k" => ZF.modelsKP Z
include Z

/-- 把尾段重新编号，ω 的像截出一段可数区间。 -/
theoremₛ oc_shift_block_l (hw : M.IsOmega ω) (wk : M.mem ω κ)
    (reg : M.IsRegularCardinal I κ) (dk : M.mem δ κ) :
    ∃ i W, M.mem i κ ∧ M.mem δ i ∧ M.IsLimitOrdinal i ∧ M.CardinalLessOrEqual I W ω ∧
      ∀ x, M.mem x W ↔ M.mem x i ∧ ¬ M.mem x δ := by
  have ok := reg.isCardinal.1
  obtain_dep ⟨α,oa,sc⟩ := KP.ordinal_successor_l k ok
  obtain_dep ⟨e,h,kk⟩ := ot_cardinal_tail_l I Z reg dk sc
  have ka := sc.predecessor_mem
  have wa := oa.transitive κ ka ω wk
  obtain_dep ⟨i,_,wi⟩ := h.inject.1.2.2 ω wa
  have ik := (h.order ω κ i κ wi kk).mp wk
  obtain ⟨z,zero,zw⟩ := hw.1.1
  obtain_dep ⟨u,_,zu⟩ := h.inject.1.2.2 z (oa.transitive ω wa z zw)
  obtain rfl := h.root_l (oa.transitive κ ka δ dk) zero zu
  have low := oa.transitive ω wa
  obtain_dep ⟨W,im⟩ := ev_image_l I Z h.inject.1 low
  have small := im.size_l I Z h.inject.1 low (hw.isOrdinal k) (ZF.exists_inclusionInjection Z I (fun _ t => t))
  refine ⟨i,W,ik,(h.order z ω δ i zu wi).mp zw,(h.limit_l k oa (hw.isLimitOrdinal k) wi).1,small,?_⟩
  intro x
  refine (im x).trans ⟨?_,?_⟩
  · rintro ⟨j,jw,jx⟩
    exact ⟨(h.order j ω x i jx wi).mp jw,fun xd => zero j ((h.order j z x δ jx zu).mpr xd)⟩
  · rintro ⟨xi,xd⟩
    have xk := ok.transitive i ik x xi
    obtain_dep ⟨j,jx⟩ := (h.range x).mpr ⟨oa.transitive κ ka x xk,
      (ok.compare_eq_l Z.1 dk xk).imp_right (fun t => t.resolve_right xd)⟩
    exact ⟨j,(h.order j ω x i jx wi).mpr xi,jx⟩

theoremₛ oc_shift_pull_l (ok : M.IsOrdinal κ) (s : Ot_shift_d I κ a b f)
    (pk : M.MemberSubset p κ) (fin : Finite_d I ω p) (av : Oc_avoid_d a b p) :
    ∃ q, M.MemberSubset q κ ∧ Ev_image_d I f q p ∧ Finite_d I ω q := by
  refine ev_finite_pull_l I Z (s.inject_l I Z ok) ?_ fin
  intro y yp
  rcases av y yp with ya | nb
  · exact ⟨y,s.fix_l I ya⟩
  rcases ok.compare_eq_l Z.1 (pk y yp) s.2.1 with eq | yb | by'
  · exact ⟨a,eq.symm ▸ s.move_l I⟩
  · exact (nb yb).elim
  · exact s.onto_l I (pk y yp) by'

/-- 从第一处越界的坐标之前选一个空位。删去这段空隙就严格减小了支撑。 -/
theoremₛ oc_support_min_l (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I κ)
    (ik : M.mem i κ) (di : M.mem δ i) (lim : M.IsLimitOrdinal i)
    (ne : ∃ p, M.mem p R) (fam : ∀ p, M.mem p R → Finite_d I ω p ∧ M.MemberSubset p κ)
    (pull : ∀ ⦃a b f p⦄, M.mem δ a → Ot_shift_d I κ a b f → M.mem p R → Oc_avoid_d a b p →
      ∃ q, M.mem q R ∧ Ev_image_d I f q p) :
    ∃ p, M.mem p R ∧ M.MemberSubset p i := by
  have ok := reg.isCardinal.1
  obtain_dep ⟨p,pr,least⟩ := op_least_l Z I hw ok ne fam
  obtain ⟨fin,pk⟩ := fam p pr
  refine ⟨p,pr,?_⟩
  intro x xp
  apply Classical.byContradiction
  intro xi
  obtainₛ S,t := ⟪b ∈ p | b ∉ i⟫
  obtain_dep ⟨b,bs,first⟩ := ok.least_eq_l Z.1 (fun b bs => pk b ((t b).mp bs).1)
    ⟨x,(t x).mpr ⟨xp,xi⟩⟩
  obtain ⟨bp,bi⟩ := (t b).mp bs
  have bk := pk b bp
  have acc : Oc_acc_d i i := ⟨⟨δ,di,di⟩,fun z zi =>
    (lim.2.2 z zi).imp fun _ h => ⟨h.1,h.2,h.1⟩⟩
  obtain_dep ⟨a,_,da,ai,bd⟩ := oc_after_finite_l I Z hw ok fin ik acc di
  have ab := ((ok.compare_eq_l Z.1 ik bk).imp_right (fun h => h.resolve_right bi)).elim
    (fun eq => eq ▸ ai) (fun ib => (ok.mem bk).transitive i ib a ai)
  have av : Oc_avoid_d a b p := by
    intro y yp
    by_cases yi : M.mem y i
    · exact .inl (bd y yp yi)
    refine .inr fun yb => ?_
    rcases first y ((t y).mpr ⟨yp,yi⟩) with eq | by'
    · exact KP.mem_irrefl_d k b (eq.symm ▸ yb)
    · exact KP.mem_irrefl_d k b ((ok.mem bk).transitive y yb b by')
  obtainₛ α,sc := ⟪succₛ(κ)⟫
  obtain_dep ⟨f,_,_,s,_⟩ := ot_gap_reindex_l I Z reg ab bk sc
  obtain_dep ⟨q,qr,im⟩ := pull da s pr av
  have move : ¬ M.PairMember I b b f := fun bb =>
    KP.mem_irrefl_d k b ((s.order_l I (s.move_l I) bb).mp ab)
  have lt := s.support_lt_l I Z ok hw fin pk (fam q qr).2 im bp move
  rcases least q qr with eq | gt
  · exact Op_lt_d.irrefl_l (eq ▸ lt)
  · exact lt.asymm_l k (fun v vp => ok.mem (pk v vp)) gt

end YesMetaZFC.SetTheory.Ideal
