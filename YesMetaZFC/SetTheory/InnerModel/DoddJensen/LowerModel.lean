import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerClubTail

/-! # 低部的内模型公理与稳定迭代分支

选择集可以保持在给定低部中。分离、收集及幂集需要秩切片，
切片缺失时会得到一条在所有更大正则基数上都达到最大层的迭代。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

def dj_lower_model_l : Structure.{u} :=
  rc_model_l Z (Dj_lower_d k) (fun _ => dj_lower_ordinal_l Z)

theorem dj_lower_choice_l : (dj_lower_model_l Z).SatisfiesSentence Axioms.choice := by
  apply rc_model_choice_l (Z := Z) (P := Dj_lower_d k) (ord := fun _ => dj_lower_ordinal_l Z)
    (fun hx => hx.transitive_l Z)
  intro A ha hn hd
  rcases ha with ⟨a, X, ⟨oa, lx⟩, ax⟩ | ⟨D, X, U, H, it, rank, ax, ah⟩
  · obtain_dep ⟨E, empty⟩ := KP.exists_empty k
    obtain_dep ⟨Y, ly⟩ := ja_value_exists_l K E a
    obtain rfl := jh_value_unique_l K lx (ja_empty_l K empty ly)
    obtain_dep ⟨C, cx, _, pick⟩ := ja_choice_set_l Z E oa ly ax hn hd
    exact ⟨C, .inl ⟨a, X, ⟨oa, lx⟩, cx⟩, pick⟩
  · obtain_dep ⟨a, oa, lx⟩ := (it.stage_l Z).level
    obtain_dep ⟨C, cx, sub, pick⟩ := ja_choice_set_l Z U oa lx ax hn hd
    obtain_dep ⟨r, V, rd, hv, av⟩ := (ZF.v_unfold_l I Z rank A).mp ah
    have cv : M.MemberSubset C V := by
      intro x hx
      obtain_dep ⟨b, ba, xb⟩ := sub x hx
      balance [v_transitive_l, av]
    exact ⟨C, .inr ⟨D, X, U, H, it, rank, cx, (ZF.v_unfold_l I Z rank C).mpr ⟨r, V, rd, hv, cv⟩⟩, pick⟩

section
variable (C : M.Models ZFC)
local_alias "z" => ZFC.models_zf_l C
local_alias "l" => ZF.modelsKP z
local_alias "N" => dj_lower_model_l z

/-- 在背景 ZFC 中，低部要么满足 ZFC，要么有一个同时控制所有高正则基数的源层。 -/
theorem dj_lower_zfc_or_tail_l {ω : M.Domain} (hw : M.IsOmega ω) :
    N.Models ZFC ∨ ∃ κ F b B W, Dj_club_tail_d l ω κ F b B W := by
  classical
  apply Classical.or_iff_not_imp_right.mpr
  intro no
  let χ : UnarySchema 1 := ⟨closedₛ dj_lower_m .newest⟩
  have rc : Rc_def_d (N := N) z Subtype.val ω χ := by
    refine ⟨fun _ _ eq => Subtype.ext eq, ?_, ?_, ?_⟩
    · exact fun x y => ⟨fun h => ⟨⟨y, x.property.transitive_l z h⟩, h, rfl⟩, fun ⟨_, h, eq⟩ => eq ▸ h⟩
    · intro x
      have read : χ.denote ⟨fun _ => ω, fun _ => ω⟩ x ↔ Dj_lower_d l x := readₛ dj_lower_sat_l l ..
      exact read.trans ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, eq⟩ => eq ▸ y.property⟩
    · intro r V rank
      rcases dj_lower_rank_or_tail_l C hw rank with ⟨T, ht, cut⟩ | ⟨κ, F, b, B, W, _, tail⟩
      · exact ⟨⟨T, ht⟩, fun x => (cut x.val).trans (and_iff_left x.property)⟩
      · exact (no ⟨κ, F, b, B, W, tail⟩).elim
  have base : N.Models ZF := Rc_def_d.zf_l (P := Dj_lower_d l) (ord := fun _ => dj_lower_ordinal_l z)
    rc (fun g _ _ _ ha hb hc _ => dj_lower_closed_l z g ha hb hc)
  refine ⟨base.1, fun s hs => ?_⟩
  cases hs with
  | zf h => exact base.2 _ h
  | choice => exact dj_lower_choice_l z

end
end YesMetaZFC.SetTheory.InnerModel
