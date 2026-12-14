import YesMetaZFC.SetTheory.InnerModel.DoddJensen.TowerAtomic
import YesMetaZFC.SetTheory.InnerModel.Jensen.RelationCoding

/-! # 从可编码集在承载层内抽回临界点以下的子集和二元关系
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {Λ ω κ L U δ V j X Y H : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "Good" => Rj_rel_d L (Dj_good_d Λ ω δ j H)
variable {f g : M.Domain → M.Domain} {P Q : M.Domain → M.Domain → Prop}
  (t : Dj_tower_d k Λ ω κ L U δ V j X Y H)
variable {D : M.Domain} (h : Rj_chart_m L (Dj_good_d Λ ω δ j H) D)

include t h
namespace Rj_chart_m

/-- 只须在一行内把列参数送入承载层，行参数由嵌入逐点固定。 -/
theoremₛ recover_l {R B} (rd : M.mem R D) (rb : M.MemberSubset R B)
    (cb : M.mem B Λ) (fix : ∀ a : Dj_node_m ω H, ∀ x, M.mem x B → Rd_entry_d x x a.p) :
    M.mem R Λ := by
  obtain_dep ⟨r, rl, rr⟩ := h.onto R rd
  obtain_dep ⟨P, good, read⟩ := (h.old.flip_l (t.algebra_l Z)).comp_l (t.algebra_l Z) h.member
  obtain_dep ⟨n, C, seq⟩ := (dj_good_iff_l).mp good
  obtain_dep ⟨a, eq⟩ := t.log.node_l Z seq.start
  obtain_dep ⟨T, _, ct, law, _⟩ := seq.row a (fun e => KP.mem_irrefl_d k n (eq ▸ e))
  have fn := ((t.base_l Z a).inject_l Z).1
  obtain_dep ⟨v, vd, rv⟩ := fn.2.2 r rl
  have cv := t.host.trans_l Z _ ((t.present_l Z a).base_l Z).2.2.1 _ vd
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ : Env M 2 := ⟨Fin.cases v (fun _ => T), fun _ => v⟩
  have sat x : φ.denote ρ x ↔ Rd_entry_d x v T := readₛ rd_entry0_sat_l Z.1 ..
  obtain_dep ⟨_,_,oa,lev⟩ := t.host.2
  obtain_dep ⟨E, ce, sep⟩ := ja_separation_l Z oa lev cb φ ρ (Fin.cases cv (fun _ => ct))
  suffices E = R from this ▸ ce
  apply Z.1.eq_of_same_members
  intro x
  refine (sep x).trans ⟨?_, fun xr => ⟨rb x xr, ?_⟩⟩
  · rintro ⟨xb, val⟩
    have xx := fix a x xb
    have xr := (law x r x v xx rv).mpr ((sat x).mp val)
    obtain_dep ⟨_, _, z, mem⟩ := (read x (fn.input_mem_of_pairMember xx) r rl).mp xr
    exact z ▸ rr ▸ mem
  · have xx := fix a x (rb x xr)
    have xl := fn.input_mem_of_pairMember xx
    obtain_dep ⟨z, zl, zx⟩ := h.onto x (h.sub x xl)
    exact (sat x).mpr ((law x r x v xx rv).mp ((read x xl r rl).mpr
      ⟨z, zl, zx, by rw [zx, rr]; exact xr⟩))

theoremₛ subset_l .. (rd) (rk : M.MemberSubset R κ) : M.mem R Λ :=
  h.recover_l Z t rd rk t.host.1 fun a => ((t.present_l Z a).base_l Z).2.2.2.2.1

theoremₛ relation_l .. (sq : M.IsCartesianProduct I B κ κ)
    (rd rb) : M.mem R Λ := by
  refine h.recover_l Z t rd rb (t.host.product_l Z t.host.1 t.host.1 sq) ?_
  intro a p pb
  obtain_dep ⟨x, xk, y, yk, pair⟩ := (sq p).mp pb
  obtain ⟨s, _, _, _, fix, _⟩ := (t.present_l Z a).base_l Z
  obtain_dep ⟨_, _, _, _, src, dst, m⟩ := s.graph
  have xx := fix x xk
  have yy := fix y yk
  have pl := t.pair_l Z (m.inject.1.input_mem_of_pairMember xx) (m.inject.1.input_mem_of_pairMember yy) pair
  obtain_dep ⟨q, _, pq⟩ := m.inject.1.2.2 p pl
  have tag := (m.kpair_l k src dst (t.trans_l Z) s.trans xx yy pq).mp pair
  exact I.unique tag pair ▸ pq

/-- 在任何可编码的扩张内，原测度的所有成员已经落回底层，因此该谓词的解释不再增长。 -/
theoremₛ trace_l {A} (bound : ∀ x, M.mem x A → M.MemberSubset x κ)
    (cut : Ra_cut_d A X U) : Good (fun x _ => M.mem (h.π x) A) := by
  refine (h.old.comp_l (t.algebra_l Z) (t.predicate_l Z)).congr_l ?_
  intro x xl _ _
  constructor
  · rintro ⟨y, _, xy, yu⟩
    exact xy.symm ▸ (cut.1 y yu).2
  · intro xa
    have small := bound _ xa
    have low := t.power _ small (h.subset_l Z t (h.into_l xl) small)
    have xu := cut.2 _ low xa
    obtain_dep ⟨_, _, iw⟩ := t.omega.1.1
    obtain_dep ⟨a, _⟩ := t.log.node_l Z iw
    exact ⟨_, (t.present_l Z a).2.2.1 _ xu, rfl, xu⟩

end Rj_chart_m

end YesMetaZFC.SetTheory.InnerModel
