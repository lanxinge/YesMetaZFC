import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseCofinality
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerPowersComplete
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreFront

/-! # 用单个遗传小参数恢复有界核心模型

在相对构造类里先列出足够高的鼠模型切片。给定初段的每个成员都在这个类里时，
用缺口标记切下的正是该初段。结合凝聚，只需一个参数即可恢复整个遗传片段。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω κ θ r A x : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
include hw

theoremₛ Dj_front_d.collect_l {B} (hr : M.IsOrdinal r) (front : Dj_front_d k ω r A)
    (all : ∀ s, M.mem s A → Dj_mouse_construct_d B s) : Dj_mouse_construct_d B A := by
  obtain_dep ⟨T, tc⟩ := ZF.tc_exists_l I Z B
  let N := Relative.la_model_l T K
  let W := Relative.la_model_zf_l T Z tc.1
  let l := ZF.modelsKP W
  let e : N.Domain → M.Domain := Subtype.val
  have im := Relative.la_inner_l Z tc.1
  obtainₛ w, wo := ⟪ωₛ[N]⟫
  have eq : w.val = ω := KP.kp_omega_image_eq_l l k e im.inj im.full wo hw
  have wh : M.IsOmega w.val := eq.symm ▸ hw
  obtain_dep ⟨u, V, rank, av⟩ := ZF.v_cover_l I Z A
  let b : N.Domain := ⟨u, Relative.la_ordinal_l T K tc.1 (v_ordinal_l I rank)⟩
  let d : N.Domain := ⟨r, Relative.la_ordinal_l T K tc.1 hr⟩
  have ob := (KP.kp_ord_image_l l k e im.inj im.full (a := b)).mpr (v_ordinal_l I rank)
  obtain_dep ⟨U, R, low, read⟩ := dj_slice_l W w ob
  have family s su := ((read s).mp su).2
  have each s (su : M.mem s U.val) : Dj_mouse_code_d k ω s := by
    obtain_dep ⟨z, zu, rfl⟩ := (im.full U s).mp su
    have mouse : Dj_mouse_code_d k w.val z.val := (im.dj_mouse_l W Z wo wh).mp (family z zu)
    exact eq ▸ mouse
  have sub : M.MemberSubset A U.val := by
    intro s sa
    let z : N.Domain := ⟨s, (Dj_mouse_construct_d.seed_iff_l Z tc).mp (all s sa)⟩
    have rv := (rk_image_mem_l W Z e im.inj im.full low rank z).mpr (v_transitive_l I rank A av s sa)
    have m : Dj_mouse_code_d k w.val s := eq.symm ▸ (front s sa).1.mouse_l
    exact (read z).mpr ⟨rv, (im.dj_mouse_l W Z wo wh).mpr m⟩
  obtain_dep ⟨t, tu, cut⟩ := front.index_l C hw sub each
  let i : N.Domain := ⟨t, tu.elim (fun h => Relative.la_transitive_l T K tc.1 U.property h)
    (fun h => h.symm ▸ U.property)⟩
  have mark : N.mem i U ∨ i = U := tu.imp id (fun same => Subtype.ext same)
  have cut' : Dj_cut_d k w.val U.val d.val i.val A := eq.symm ▸ cut
  obtain_dep ⟨a, ha⟩ := im.dj_cut_l W C (r := d) wo wh mark family cut'
  exact ⟨T, tc, ha ▸ a.property⟩

open Ideal

/-- 后继基数只用于控制单个集合的传递闭包。比较点 θ 可以是任意正则不可数基数。 -/
theoremₛ dj_local_seed_l (wt : M.mem ω θ) (reg : M.IsRegularCardinal I θ) :
    (∃ A, Hmem_d I θ A ∧ ∀ x, Hmem_d I θ x → Dj_core_d k ω x → Dj_mouse_construct_d A x) ∨
      (∃ Y U, Dj_iterable_d k θ Y U ∧ ∀ x, Hmem_d I θ x → Dj_core_d k ω x → M.mem x Y) := by
  have localize {x} (h : Hmem_d I θ x) :
      ∃ κ ζ, M.mem κ θ ∧ M.IsInfiniteCardinal I ω κ ∧ M.IsHartogsNumber I ζ κ ∧
        M.MemberSubset ζ θ ∧ Hmem_d I ζ x := by
    obtain_dep ⟨T, i, tc, it, size⟩ := h
    obtain_dep ⟨κ, kt, inf, ik, _⟩ := ZF.common_cardinal_l I Z reg.isCardinal.1 wt it wt
    obtain_dep ⟨ζ, next⟩ := ZF.exists_hartogsNumber Z I κ
    have iz := (next.2 i (reg.isCardinal.1.mem it)).mpr ik
    refine ⟨κ, ζ, kt, inf, next, ?_, T, i, tc, iz, size⟩
    rcases KP.ordinal_trichotomy_l k next.1 reg.isCardinal.1 with eq | lt | gt
    · exact eq ▸ fun _ m => m
    · exact reg.isCardinal.1.transitive ζ lt
    · exact (ZF.cardinal_not_le_member_l I Z reg.isCardinal kt ((next.2 θ reg.isCardinal.1).mp gt)).elim
  obtain_dep ⟨F, club⟩ := oc_club_filter_exists_l Z θ
  rcases dj_height_alternative_l C hw wt reg club with ⟨B, small, all⟩ | ⟨b, Y, U, strict, level⟩
  · refine .inl ⟨B, small, fun x hx cx => ?_⟩
    obtain_dep ⟨κ, ζ, _, inf, nt, zt, xz⟩ := localize hx
    obtain_dep ⟨r, E, T, a, X, rz, lim, _, front, tc, az, ly, xx, _, low⟩ := cx.condense_l C hw inf nt xz
    have mice s (se : M.mem s E) : Dj_mouse_construct_d B s := by
      obtain_dep ⟨S, i, ts, iz, si⟩ := low s se
      exact all s ⟨S, i, ts, zt i iz, si⟩ (front s se).1.mouse_l
    have eb := front.collect_l C hw lim.1 mice
    exact eb.mono_l Z ⟨T, tc, a, X, ⟨nt.1.mem az, ly⟩, xx⟩
  · refine .inr ⟨Y, U, (level ω wt).iterable, fun x hx cx => ?_⟩
    obtain_dep ⟨κ, ζ, kt, inf, nt, zt, xz⟩ := localize hx
    exact (level κ kt).hereditary_l C hw inf nt zt reg strict club xz cx

end YesMetaZFC.SetTheory.InnerModel
