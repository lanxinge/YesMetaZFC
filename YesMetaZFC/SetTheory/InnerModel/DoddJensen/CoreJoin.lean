import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreHeight

/-! # 一族鼠模型的共同生成元

在含整族的传递相对类里收集迭代的两个坐标。在背景中由同一族的
比较高度取并。两次构造逐点相同，因此所得单测度层既能恢复每一只
鼠模型，又可在原相对类内构造。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

namespace Relative
variable (Z : M.Models ZF) {ω A i S : M.Domain}
local_alias "k" => ZF.modelsKP Z
local_alias "K₀" => ZF.models_kpi_l Z
local_alias "N" => la_model_l S K₀

theoremₛ la_target_unions_l (hw : M.IsOmega ω) (oi : M.IsOrdinal i) (tr : M.TransitiveSet S)
    (hA : La_d S A) (fam : ∀ s, M.mem s A → Dj_mouse_code_d k ω s) :
    ∃ B W, La_d S B ∧ La_d S W ∧
      (∀ x, M.mem x B ↔ ∃ s Y V, M.mem s A ∧ Dj_target_d k i s Y V ∧ M.mem x Y) ∧
      ∀ x, M.mem x W ↔ ∃ s Y V, M.mem s A ∧ Dj_target_d k i s Y V ∧ M.mem x V := by
  let z := la_model_zf_l S Z tr
  let l := ZF.modelsKP z
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have full := la_full_l S K₀ tr
  let a : N.Domain := ⟨A, hA⟩
  let j : N.Domain := ⟨i, la_ordinal_l S K₀ tr oi⟩
  obtain_dep ⟨w, ho, _⟩ := KPi.exists_omega_l (ZF.models_kpi_l z)
  have eq := KP.kp_omega_image_eq_l l k e ei full ho hw
  subst ω
  have inside (s : N.Domain) (sa : N.mem s a) : Dj_mouse_code_d l w s :=
    ((la_inner_l Z tr).dj_mouse_l z Z ho hw).mpr (fam (e s) sa)
  have oj := (KP.kp_ord_image_l l k e ei full (a := j)).mpr oi
  obtain_dep ⟨B, W, left, right⟩ := dj_target_unions_l z oj inside
  have pull s Y V (sa : M.mem s A) (t : Dj_target_d k i s Y V) :
      ∃ u y v : N.Domain, N.mem u a ∧ Dj_target_d l j u y v ∧ e y = Y ∧ e v = V := by
    obtain_dep ⟨u, ua, rfl⟩ := (full a s).mp sa
    obtain_dep ⟨y, v, h⟩ := (inside u ua).target_l z oj
    exact ⟨u, y, v, ua, h, (h.image_l l k e ei full).unique_l Z t⟩
  refine ⟨e B, e W, B.property, W.property, fun x => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩⟩
  · intro xb
    obtain_dep ⟨u, ub, rfl⟩ := (full B x).mp xb
    obtain_dep ⟨s, y, v, sa, h, uy⟩ := (left u).mp ub
    exact ⟨e s, e y, e v, sa, h.image_l l k e ei full, uy⟩
  · rintro ⟨s, Y, V, sa, h, xy⟩
    obtain_dep ⟨u, y, v, ua, t, rfl, _⟩ := pull s Y V sa h
    obtain_dep ⟨z, zy, rfl⟩ := (full y x).mp xy
    exact (left z).mpr ⟨u, y, v, ua, t, zy⟩
  · intro xw
    obtain_dep ⟨u, uw, rfl⟩ := (full W x).mp xw
    obtain_dep ⟨s, y, v, sa, h, uv⟩ := (right u).mp uw
    exact ⟨e s, e y, e v, sa, h.image_l l k e ei full, uv⟩
  · rintro ⟨s, Y, V, sa, h, xv⟩
    obtain_dep ⟨u, y, v, ua, t, _, rfl⟩ := pull s Y V sa h
    obtain_dep ⟨z, zv, rfl⟩ := (full v x).mp xv
    exact (right z).mpr ⟨u, y, v, ua, t, zv⟩

end Relative

section
variable (C : M.Models ZFC) {ω δ A : M.Domain}
local_alias "z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP z
local_alias "K₀" => ZF.models_kpi_l z

/-- 共同生成元在 L(A) 中，并且它生成的相对类逐个包含 A 的成员。 -/
theoremₛ dj_family_join_l (hw : M.IsOmega ω) (od : M.IsOrdinal δ)
    (fam : ∀ s, M.mem s A → Dj_mouse_code_d k ω s) (ne : ∃ s, M.mem s A) :
    ∃ κ F b Y W t, M.mem δ κ ∧ Dj_compare_stage_d k ω κ F ∧ M.IsOrdinal b ∧
      Ja_value_d F b Y ∧ Ra_cut_d F Y W ∧ Dj_iterable_d k κ Y W ∧ Rd_triple_d t κ Y W ∧
      Dj_mouse_construct_d A t ∧ ∀ s, M.mem s A → Dj_mouse_construct_d t s := by
  obtain_dep ⟨κ, F, b, Y, W, dk, st, ob, ly, cut, it, total, _, pre⟩ := dj_family_stage_l C hw od fam ne
  obtain_dep ⟨S, tc⟩ := ZF.tc_exists_l (kp_pair_l k) z A
  have hA := Relative.la_transitive_l S K₀ tc.1 (Relative.la_seed_l S K₀) tc.2.1
  obtain_dep ⟨B, P, bs, ps, left, right⟩ := Relative.la_target_unions_l z hw st.2.1.isCardinal.1 tc.1 hA fam
  have hit s X U (sa : M.mem s A) (t : Dj_target_d k κ s X U) :
      M.MemberSubset X Y ∧ Ra_cut_d F X U := by
    obtain_dep ⟨a, ma, ab⟩ := total s sa
    obtain_dep ⟨_, X', U', lx, cu, _, _, _, t'⟩ := ma.level_l z
    obtain ⟨rfl, rfl⟩ := t.unique_l z t'
    exact ⟨ja_value_mono_l K₀ ab lx ly, cu⟩
  have eq : B = Y := by
    apply z.1.eq_of_same_members
    intro x
    refine (left x).trans ⟨?_, ?_⟩
    · rintro ⟨s, X, U, sa, t, xx⟩
      exact (hit s X U sa t).1 x xx
    · intro xy
      obtain_dep ⟨s, a, X, U, sa, ma, lx, cu, xx⟩ := pre x xy
      obtain_dep ⟨_, X', U', lx', _, _, _, _, t'⟩ := ma.level_l z
      obtain rfl := ja_value_unique_l K₀ lx lx'
      exact ⟨s, X, U', sa, t', xx⟩
  subst B
  have pc : Ra_cut_d F Y P := by
    refine ⟨?_, ?_⟩
    · intro x xp
      obtain_dep ⟨s, X, U, sa, t, xu⟩ := (right x).mp xp
      obtain ⟨sub, c⟩ := hit s X U sa t
      exact ⟨sub x (c.1 x xu).1, (c.1 x xu).2⟩
    · intro x xy xf
      obtain_dep ⟨s, X, U, sa, t, xx⟩ := (left x).mp xy
      exact (right x).mpr ⟨s, X, U, sa, t, (hit s X U sa t).2.2 x xx xf⟩
  obtain rfl := ra_cut_unique_l z.1 cut pc
  obtain_dep ⟨t, code⟩ := pc_triple_exists_l k κ Y W
  have ks := Relative.la_ordinal_l S K₀ tc.1 st.2.1.isCardinal.1
  have ts := Relative.la_closed_l S K₀ .triple ks bs ps (rd_triple_value_l z.1 code)
  refine ⟨κ, F, b, Y, W, t, dk, st, ob, ly, cut, it, code, ⟨S, tc, ts⟩, fun s sa => ?_⟩
  obtain_dep ⟨a, ma, ab⟩ := total s sa
  obtain ⟨_, yt, wt⟩ := Dj_mouse_construct_d.coordinates_l z code
  balance [ma.recover_l z]

end
end YesMetaZFC.SetTheory.InnerModel
