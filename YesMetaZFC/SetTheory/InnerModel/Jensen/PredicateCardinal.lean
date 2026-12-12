import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSubsetHull
import YesMetaZFC.Model.SetTheory.LevyReflection.SmallImage
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed

/-! # 子集谓词的 Jensen 层基数界

逆坍塌固定底集及其中的点，因而固定载体里的所有底集子集，无需限制谓词大小。若高度大于 μ，
凝聚使随后出现的每个低子集都落到高度至多 μ 大的初段。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC) {ω μ κ a F X : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

theorem rt_h_kpi_l {τ H : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal τ) (wt : M.mem ω τ) (hh : H_d I τ H)
    (ne : Nonempty {x // M.mem x H}) : (rt_model_l H ne).Models KPi := by
  have tr := ZF.h_transitive_l I Z hh
  obtain_dep ⟨c, R, hm⟩ := smdl_membership_l I Z ⟨ω, ZF.h_ordinal_l I Z lim hh wt⟩
  have src : Smem_d I c H R := hm
  have mdl := mh_h_kp_l C hw lim wt hh src
  apply rt_model_kpi_l Z tr ne
  refine ⟨rt_model_ext_l Z.1 tr ne, fun s hs => ?_⟩
  rw [Structure.satisfiesSentence_iff]
  exact fun g => (smem_formula_l I src ne s.formula ⟨Fin.elim0, g⟩).mpr
    ((Structure.satisfiesSentence_iff _ s).mp (mdl.2 s hs) g)

variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
  (ok : M.IsOrdinal κ) (km : M.CardinalLessOrEqual I κ μ)
  (pred : ∀ x, M.mem x F → M.MemberSubset x κ) (oa : M.IsOrdinal a) (lx : Ja_value_d F a X)
include hw inf ok km pred oa lx

theorem ja_cardinal_bound_l (am : M.CardinalLessOrEqual I a μ) : M.CardinalLessOrEqual I X μ := by
  obtain_dep ⟨b, ob, ab⟩ := KP.ordinal_successor_l k oa
  obtain_dep ⟨r, or', kr⟩ := KP.ordinal_successor_l k ok
  obtain_dep ⟨U, hu⟩ := KP.exists_unionOfTwo k b r
  obtain_dep ⟨T, ht⟩ := KP.exists_unionOfTwo k U ω
  obtain_dep ⟨E, he⟩ := KP.exists_insert k T ω
  obtain_dep ⟨P, hp⟩ := KP.exists_insert k E F
  have succ {x y} (s : M.SuccessorOf y x) (xm : M.CardinalLessOrEqual I x μ) :=
    ZF.infinite_insert_l I Z hw inf xm (S := y) (a := x) (fun z => (s z).trans
      (or_congr_right ⟨Z.1.eq_of_same_members z x, fun e => e ▸ fun _ => Iff.rfl⟩))
  have um := ZF.infinite_union_two_l I Z hw inf (succ ab am) (succ kr km) hu
  have tm := ZF.infinite_union_two_l I Z hw inf um inf.2 ht
  have pm := ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf tm he) hp
  have ep : M.MemberSubset E P := fun x hx => (hp x).mpr (.inl hx)
  have tp : M.MemberSubset T P := fun x hx => ep x ((he x).mpr (.inl hx))
  have up : M.MemberSubset U P := fun x hx => tp x ((ht x).mpr (.inl hx))
  obtain_dep ⟨B, j, h, small, _, hit⟩ := ZFC.lr_small_model_l C hw inf [] pm
    (fun x hx => tp x ((ht x).mpr (.inr hx))) (ep ω ((he ω).mpr (.inr rfl)))
  obtain_dep ⟨bb, _⟩ := h.fixed_l Z hw ob.transitive
    (fun x hx => (hit x (up x ((hu x).mpr (.inl hx)))).imp fun _ p => p.2)
  obtain_dep ⟨_, fix⟩ := h.fixed_l Z hw or'.transitive
    (fun x hx => (hit x (up x ((hu x).mpr (.inr hx)))).imp fun _ p => p.2)
  have kk := fix κ kr.predecessor_mem
  have point i (ik : M.mem i κ) := fix i ((kr i).mpr (.inl ik))
  obtain_dep ⟨G, gb, gf⟩ := hit F ((hp F).mpr (.inr rfl))
  obtain_dep ⟨_, _, _, _, _, tv, src, dst, g, _⟩ := h.graph
  have same x (xb : M.mem x B) : M.mem x G ↔ M.mem x F := by
    obtain_dep ⟨y, xy⟩ := h.value_l xb
    have stable := g.fixed_subset_l Z hw h.trans tv src dst kk point xb
    refine (h.mem_l Z hw xy gf).trans ⟨fun yf => ?_, fun xf => ?_⟩
    · have xk := (g.subset_l Z hw h.trans tv src dst xy kk).mpr (pred y yf)
      exact h.unique_l xy (stable xk) ▸ yf
    · exact h.unique_l (stable (pred x xf)) xy ▸ xf
  obtain_dep ⟨Y, ly⟩ := ja_value_exists_l h.native ⟨G, gb⟩ ⟨a, bb a ab.predecessor_mem⟩
  have image := ly.image_l Subtype.val (fun _ _ h => Subtype.ext h) (rt_model_full_l h.trans h.ne_l)
  have yb := h.trans Y.val Y.property
  have eq := ja_value_unique_l K (ja_value_congr_l K oa image (fun x hx => same x (yb x hx))) lx
  obtain_dep ⟨_, f⟩ := small
  obtain_dep ⟨_, i⟩ := ZF.exists_inclusionInjection Z I yb
  exact eq ▸ ZF.exists_compositionInjection Z I i f

theorem ja_subsets_stable_l (large : ¬ M.CardinalLessOrEqual I a μ) {b Y : M.Domain}
    (ob : M.IsOrdinal b) (ly : Ja_value_d F b Y) (ky : M.mem κ Y) :
    ∀ x, M.mem x Y → M.MemberSubset x κ → M.mem x X := by
  intro x xy xk
  obtain_dep ⟨c, T, oc, _, lt, _, xt, small, _⟩ :=
    ja_subset_hull_l C hw inf ok km pred ob ly ky xy (.inl xk)
  have sub : M.MemberSubset c a := by
    rcases KP.ordinal_trichotomy_l k oc oa with eq | ca | ac
    · exact eq ▸ fun _ h => h
    · exact oa.transitive c ca
    · have at' : M.MemberSubset a T := fun i hi => ja_value_ordinals_l K oc lt i (oc.transitive a ac i hi)
      obtain_dep ⟨_, f⟩ := ZF.exists_inclusionInjection Z I at'
      obtain_dep ⟨_, g⟩ := small
      exact (large (ZF.exists_compositionInjection Z I f g)).elim
  balance [ja_value_mono_l K]

theorem ja_large_step_l (kx : M.mem κ X) (big : ¬ M.CardinalLessOrEqual I X μ) :
    ∃ b Y, M.SuccessorOf b a ∧ Ja_value_d F b Y ∧ ∀ x, M.mem x Y → M.MemberSubset x κ → M.mem x X := by
  obtain_dep ⟨b, ob, ab⟩ := KP.ordinal_successor_l k oa
  obtain_dep ⟨Y, ly⟩ := ja_value_exists_l K F b
  have ky := ja_value_trans_l K ly X (ja_value_mem_l K ab.predecessor_mem lx ly) κ kx
  have large := fun am => big (ja_cardinal_bound_l C hw inf ok km pred oa lx am)
  exact ⟨b, Y, ab, ly, by balance [ja_subsets_stable_l]⟩

end YesMetaZFC.SetTheory.InnerModel
