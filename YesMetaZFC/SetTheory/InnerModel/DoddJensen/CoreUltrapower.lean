import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPowerCoherence
import YesMetaZFC.Model.SetTheory.LevyReflection.Gaifman

/-! # 核心模型的类超幂与共尾常值图

类定义同时量化所有传递的 K 集合。任意给定集合都装入某个正则遗传片段，
因而可以统一比较所有出现的局部图。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X Y j T W' q V x y z : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
open FilterZF
include hw

/-- V 是 K 的全幂集上的相对超滤，所有 K 集合的函数超幂在背景中良基。 -/
structure Dj_core_ultra_d (p : M.Models KP) (ω κ V : M.Domain) : Prop where
  index : Dj_core_d p ω κ
  measure : ∃ P, Dj_power_d p ω κ P ∧ Rel_ultra_d κ P V
  wf : Dj_power_wf_d p ω κ V

def Dj_piece_d (p : M.Models KP) (ω κ V X Y j : M.Domain) : Prop :=
  Dj_core_d p ω X ∧ M.TransitiveSet X ∧ Dj_up_d p ω κ X V Y j

def Dj_ult_d (p : M.Models KP) (ω κ V y : M.Domain) : Prop :=
  ∃ X Y j, Dj_piece_d p ω κ V X Y j ∧ M.mem y Y

def Dj_jump_d (p : M.Models KP) (ω κ V x y : M.Domain) : Prop :=
  ∃ X Y j, Dj_piece_d p ω κ V X Y j ∧ Rd_entry_d x y j

namespace Dj_core_ultra_d
variable (u : Dj_core_ultra_d k ω κ V)
include u

theoremₛ cover_l (cx : Dj_core_d k ω x) :
    ∃ X Y j, Dj_piece_d k ω κ V X Y j ∧ M.mem κ X ∧ M.mem x X := by
  let v : D.Domain := ⟨κ, u.index⟩
  let y : D.Domain := ⟨x, cx⟩
  have im := dj_core_inner_l Z ω
  obtainₛ o, wo := ⟪ωₛ[D]⟫ via W
  have eq := KP.kp_omega_image_eq_l l k e im.inj im.full wo hw
  obtainₛ B, pair := ⟪{v, y}⟫ via l
  obtain_dep ⟨t, H, reg, ot, hh, bh⟩ := ZFC.h_cover_l J (dj_core_zfc_l C hw) wo B
  have tr := ZF.h_transitive_l J W hh
  have vh := tr B bh v ((pair v).mpr (.inl rfl))
  have yh := tr B bh y ((pair y).mpr (.inr rfl))
  have wt : M.mem ω t.val := Eq.mp (congrArg (fun z => M.mem z t.val) eq) ot
  obtain_dep ⟨P, pow, ultra⟩ := u.measure
  obtain_dep ⟨A, j, up⟩ := dj_power_collapse_l C hw reg wt hh vh pow ultra
    (fun {_ _ _ _ _ _ _} src ul => u.wf H.property src ul)
  exact ⟨H.val, A, j, ⟨H.property, image_transitive_l e im.full tr, up⟩, vh, yh⟩

theoremₛ extend_l (low : Dj_piece_d k ω κ V X Y j) (high : Dj_piece_d k ω κ V T W' q)
    (sub : M.MemberSubset X T) : M.MemberSubset Y W' ∧ ∀ x y, Rd_entry_d x y j → Rd_entry_d x y q := by
  obtain_dep ⟨_, _, filt⟩ := u.measure
  exact low.2.2.coherent_l Z hw filt.base filt.proper u.index low.1 low.2.1 high.2.2 sub

/-- 小片段的目标正是大图在小片段载体上的值。 -/
theoremₛ value_l (low high)
    (xt : M.mem X T) : Rd_entry_d X Y q := by
  obtain_dep ⟨_, _, filt⟩ := u.measure
  obtain_dep ⟨_, _, r⟩ := low.2.2.rows_l Z filt.base
  obtain_dep ⟨_, _, s⟩ := high.2.2.rows_l Z filt.base
  obtain_dep ⟨_, _, _, _, _, _, elem⟩ := high.2.2.elementary
  obtain_dep ⟨L, _, xl⟩ := elem.1.1.2.2 X xt
  have sub := high.2.1 X xt
  have agree := r.coherent_l Z hw s u.index low.1 low.2.1 low.2.2.trans high.2.2.trans sub filt.proper
  have eq : L = Y := by
    apply Z.1.eq_of_same_members
    intro z
    constructor
    · intro zl
      obtain_dep ⟨f, cf, fn, fz⟩ := s.below_l Z hw u.index high.1 high.2.1 high.2.2.trans filt.proper xl zl
      obtain_dep ⟨y, yy, fy⟩ := r.values.2.1 f ((r.space f).mpr ⟨cf, fn⟩)
      exact (fn0_function_l k s.values).1.2 f y z (agree f y fy) fz ▸ yy
    · intro zy
      obtain_dep ⟨f, fz⟩ := r.onto z zy
      obtain_dep ⟨_, g, val, gl⟩ := (s.constant X L).mp xl
      exact (s.member (agree f z fz) gl).mpr ⟨κ, filt.base.top, fun i ik => by
        obtain_dep ⟨v, vx, iv⟩ := (r.function_l Z fz).2.2.1 i ik
        exact ⟨v, sub v vx, X, xt, iv, val i ik, vx⟩⟩
  exact eq ▸ xl

theoremₛ ordinal_l (oa : M.IsOrdinal x) : Dj_ult_d k ω κ V x := by
  obtain_dep ⟨s, os, next⟩ := KP.ordinal_successor_l k oa
  obtain_dep ⟨X, Y, j, part, _, sx⟩ := u.cover_l C hw (dj_core_ordinal_l Z s os)
  obtain_dep ⟨_, _, _, _, src, dst, map⟩ := part.2.2.elementary
  obtain_dep ⟨t, ty, st⟩ := map.1.1.2.2 s sx
  have le := map.ordinal_le_l Z hw part.2.1 part.2.2.trans src dst st os
  exact ⟨X, Y, j, part, part.2.2.trans t ty x (le x next.predecessor_mem)⟩

end Dj_core_ultra_d

end YesMetaZFC.SetTheory.InnerModel
