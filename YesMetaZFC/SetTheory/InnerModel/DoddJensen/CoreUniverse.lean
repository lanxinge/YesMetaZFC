import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreSlice

/-! # Dodd–Jensen 的 L{鼠模型} 满足 ZFC

每个参数都是一个完整秩段的鼠模型集。给定多个参数，取其秩的共同界，
即可在同一个相对模型中进行分离、收集和幂集构造。选择集也取自同一个
相对模型，所用良序由比较并层自身给出。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

theorem rc_model_congr_l (Z : M.Models ZF) {P Q : M.Domain → Prop}
    (hp : ∀ a, M.IsOrdinal a → P a) (hq : ∀ a, M.IsOrdinal a → Q a) (h : ∀ x, P x ↔ Q x) :
    rc_model_l Z P hp = rc_model_l Z Q hq := by
  obtain rfl : P = Q := funext fun x => propext (h x)
  rfl

section
variable (Z : M.Models ZF) {ω r A S x y : M.Domain}
local_alias "k" => ZF.modelsKP Z
local_alias "K₀" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
theorem Dj_mouse_construct_d.seed_iff_l (tc : Tc_d A S) :
    Dj_mouse_construct_d A x ↔ Relative.La_d S x :=
  ⟨fun ⟨_, ht, h⟩ => tc_unique_l Z.1 ht tc ▸ h, fun h => ⟨S, tc, h⟩⟩

theorem dj_core_of_single_l (hx : Dj_constructible_d k ω x) : Dj_core_d k ω x := by
  rcases hx with h | ⟨s, m, h⟩
  · obtain_dep ⟨r, empty⟩ := KP.exists_empty k
    obtain_dep ⟨A, a⟩ := dj_slice_l Z ω (Structure.IsOrdinal.of_no_members empty)
    exact ⟨r, A, a, dj_mouse_construct_of_l_l Z h⟩
  · obtain_dep ⟨r, V, vr, sv⟩ := ZF.v_cover_l I Z s
    obtain_dep ⟨A, a⟩ := dj_slice_l Z ω (v_ordinal_l I vr)
    refine ⟨r, A, a, Dj_mouse_construct_d.mono_l Z (s := s) ?_ h⟩
    obtain_dep ⟨B, vb, read⟩ := a
    obtain rfl := ZF.v_unique_l I Z vr vb
    exact (dj_mouse_construct_self_l Z A).transitive_l Z ((read s).mpr ⟨sv, m⟩)

theorem Dj_core_d.transitive_l (hx : Dj_core_d k ω x) (yx : M.mem y x) : Dj_core_d k ω y := by
  obtain_dep ⟨r, A, a, h⟩ := hx
  exact ⟨r, A, a, h.transitive_l Z yx⟩

theorem dj_core_ordinal_l (a : M.Domain) (oa : M.IsOrdinal a) : Dj_core_d k ω a :=
  dj_core_of_single_l Z (dj_constructible_ordinal_l Z oa)

def dj_core_model_l (ω : M.Domain) : Structure.{u} :=
  rc_model_l Z (Dj_core_d k ω) (dj_core_ordinal_l Z)

/-- 把任意给定集合中的全部核心模型成员放入一个完整切片生成的相对类。 -/
theorem dj_core_bound_l (hw : M.IsOmega ω) (X : M.Domain) :
    ∃ r A, Dj_slice_d k ω r A ∧ ∀ x, M.mem x X → Dj_core_d k ω x → Dj_mouse_construct_d A x := by
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  let φ : UnarySchema 1 := ⟨closedₛ dj_core_m (.bound 1) .newest⟩
  have sat x : φ.denote ρ x ↔ Dj_core_d k ω x := readₛ dj_core_sat_l k ..
  obtain_dep ⟨B, sep⟩ := ZF.separation_exists_d Z φ ρ X
  let ψ : BinarySchema 1 := ⟨closedₛ .existsE (.conj (dj_slice_m (.bound 3) (.bound 1) .newest)
    (dj_mouse_construct_m .newest (.bound 2)))⟩
  have read x r : ψ.denote ρ x r ↔ ∃ A, Dj_slice_d k ω r A ∧ Dj_mouse_construct_d A x := by
    simp only [schema_read, ψ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      dj_slice_sat_l k, dj_mouse_construct_sat_l k]
    rfl
  obtain_dep ⟨D, bound⟩ := ZF.collection_exists_d Z ψ ρ B (fun x xb =>
    ((sat x).mp ((sep x).mp xb).2).imp fun r h => (read x r).mpr h)
  obtain_dep ⟨T, tr, dt⟩ := KPi.transitive_cover_l K₀ D
  obtain_dep ⟨b, ob, ord⟩ := KP.ordinal_part_l k tr
  obtain_dep ⟨U, u⟩ := dj_slice_l Z ω ob
  refine ⟨b, U, u, fun x xx hx => ?_⟩
  obtain_dep ⟨r, rd, h⟩ := bound x ((sep x).mpr ⟨xx, (sat x).mpr hx⟩)
  obtain_dep ⟨A, a, ha⟩ := (read x r).mp h
  have o : M.IsOrdinal r := a.elim fun _ h => v_ordinal_l I h.1
  have rb := (ord r).mpr ⟨tr D dt r rd, o⟩
  exact (a.initial_l Z hw u (ob.transitive r rb)).mono_l Z ha

theorem dj_core_rank_l {V : M.Domain} (hw : M.IsOmega ω) (rank : V_d I r V) :
    ∃ D, Dj_core_d k ω D ∧ ∀ x, M.mem x D ↔ M.mem x V ∧ Dj_core_d k ω x := by
  obtain_dep ⟨b, B, sb, all⟩ := dj_core_bound_l Z hw V
  obtain_dep ⟨D, db, read⟩ := dj_generator_rank_cut_l Z B rank
  exact ⟨D, ⟨b, B, sb, db⟩, fun x => (read x).trans (and_congr_right fun xv =>
    ⟨fun hx => ⟨b, B, sb, hx⟩, all x xv⟩)⟩

end

section
variable (C : M.Models ZFC) {ω r A T : M.Domain}
local_alias "z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP z
local_alias "K₀" => ZF.models_kpi_l z
local_alias "I" => kp_pair_l k

/-- 完整切片与它的单测度比较并层互相可构造。 -/
theorem Dj_slice_d.stage_l (hw : M.IsOmega ω) (a : Dj_slice_d k ω r A) (ne : ∃ s, M.mem s A) :
    ∃ κ F b Y W t, Dj_compare_stage_d k ω κ F ∧ M.IsOrdinal b ∧ Ja_value_d F b Y ∧
      Ra_cut_d F Y W ∧ Dj_iterable_d k κ Y W ∧ Rd_triple_d t κ Y W ∧
      Dj_mouse_construct_d A t ∧ Dj_mouse_construct_d t A := by
  obtain_dep ⟨V, vr, read⟩ := a
  obtain_dep ⟨κ, F, b, Y, W, t, _, st, ob, ly, cut, it, code, ta, all⟩ :=
    dj_family_join_l C hw (v_ordinal_l I vr) (fun s hs => ((read s).mp hs).2) ne
  exact ⟨κ, F, b, Y, W, t, st, ob, ly, cut, it, code, ta,
    Dj_slice_d.collect_l z hw ⟨V, vr, read⟩ all⟩

theorem Dj_slice_d.zfc_l (hw : M.IsOmega ω) (a : Dj_slice_d k ω r A) (tc : Tc_d A T) :
    (Relative.la_model_l T K₀).Models ZFC := by
  classical
  have ord : ∀ x, M.IsOrdinal x → Relative.La_d T x := fun _ => Relative.la_ordinal_l T K₀ tc.1
  change (rc_model_l z (Relative.La_d T) ord).Models ZFC
  have sy x := Dj_mouse_construct_d.seed_iff_l z (x := x) tc
  by_cases ne : ∃ s, M.mem s A
  · obtain_dep ⟨κ, F, b, Y, W, t, _, _, _, cut, it, code, ta, at'⟩ := a.stage_l C hw ne
    obtain_dep ⟨S, sc⟩ := ZF.tc_exists_l I z t
    have eq := rc_model_congr_l z ord (P := Relative.La_d T) (Q := Relative.La_d S)
      (fun _ => Relative.la_ordinal_l S K₀ sc.1) (fun x => (sy x).symm.trans
        (Iff.trans ⟨at'.mono_l z, ta.mono_l z⟩ (Dj_mouse_construct_d.seed_iff_l z sc)))
    rw [eq]
    exact (it.stage_l z).la_zfc_l z (fun x hx => (cut.1 x hx).1) code sc
  · have hl : L_d A := l_ordinal_l K₀ (Structure.IsOrdinal.of_no_members (fun x h => ne ⟨x, h⟩))
    have eq := rc_model_congr_l z ord (P := Relative.La_d T) (Q := L_d)
      (fun _ => l_ordinal_l K₀) (fun x => (sy x).symm.trans
        ⟨Dj_mouse_construct_d.of_l_seed_l z hl, dj_mouse_construct_of_l_l z⟩)
    rw [eq]
    exact l_model_zfc_l z

end

section
variable (Z : M.Models ZF) {ω : M.Domain}
local_alias "k" => ZF.modelsKP Z
local_alias "K₀" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "N" => dj_core_model_l Z ω

theorem dj_core_full_l (a : N.Domain) (y : M.Domain) :
    M.mem y a.val ↔ ∃ b : N.Domain, N.mem b a ∧ b.val = y :=
  ⟨fun h => ⟨⟨y, a.property.transitive_l Z h⟩, h, rfl⟩, fun ⟨_, h, eq⟩ => eq ▸ h⟩

theorem dj_core_class_l (hw : M.IsOmega ω) : ∃ χ, Rc_def_d (N := N) Z Subtype.val ω χ := by
  let χ : UnarySchema 1 := ⟨closedₛ dj_core_m (.bound 1) .newest⟩
  refine ⟨χ, fun _ _ eq => Subtype.ext eq, dj_core_full_l Z, ?_, ?_⟩
  · intro x
    have sat : χ.denote ⟨fun _ => ω, fun _ => ω⟩ x ↔ Dj_core_d k ω x := readₛ dj_core_sat_l k ..
    exact sat.trans ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, eq⟩ => eq ▸ y.property⟩
  · intro r V rank
    obtain_dep ⟨D, hd, read⟩ := dj_core_rank_l Z hw rank
    exact ⟨⟨D, hd⟩, fun x => (read x.val).trans (and_iff_left x.property)⟩

theorem dj_core_zf_l (hw : M.IsOmega ω) : N.Models ZF := by
  obtain_dep ⟨_, rc⟩ := dj_core_class_l Z hw
  refine_balance [Rc_def_d.zf_l]
  intro g a b c ha hb hc y val
  obtain_dep ⟨P, pair⟩ := KP.exists_pair k a b
  obtain_dep ⟨X, ins⟩ := KP.exists_insert k P c
  obtain_dep ⟨r, A, h, all⟩ := dj_core_bound_l Z hw X
  obtain_dep ⟨T, tc⟩ := ZF.tc_exists_l I Z A
  have lift x hx h := (Dj_mouse_construct_d.seed_iff_l Z tc).mp (all x hx h)
  have ta := lift a ((ins a).mpr (.inl ((pair a).mpr (.inl rfl)))) ha
  have tb := lift b ((ins b).mpr (.inl ((pair b).mpr (.inr rfl)))) hb
  have tc' := lift c ((ins c).mpr (.inr rfl)) hc
  exact ⟨r, A, h, T, tc, Relative.la_closed_l T K₀ g ta tb tc' val⟩

end

/-- Dodd–Jensen 核心模型包含全部序数和全部生成鼠模型，满足原 ZFC 公理。 -/
theorem dj_core_zfc_l (C : M.Models ZFC) {ω : M.Domain} (hw : M.IsOmega ω) :
    (dj_core_model_l (ZFC.models_zf_l C) ω).Models ZFC := by
  let z := ZFC.models_zf_l C
  let k := ZF.modelsKP z
  let K := ZF.models_kpi_l z
  have base := dj_core_zf_l z hw
  refine ⟨base.1, fun s hs => ?_⟩
  cases hs with
  | zf h => exact base.2 _ h
  | choice =>
    apply rc_model_choice_l (Z := z) (P := Dj_core_d k ω) (ord := dj_core_ordinal_l z)
      (fun h => h.transitive_l z)
    rintro X ⟨r, A, h, T, tc, xt⟩ hn hd
    let N := Relative.la_model_l T K
    let a : N.Domain := ⟨X, xt⟩
    have full := Relative.la_full_l T K tc.1
    obtain_dep ⟨D, pick⟩ := ZFC.choice_set_l (h.zfc_l C hw tc) a (by
      intro b hb
      obtain_dep ⟨x, hx⟩ := hn b.val hb
      exact ((full b x).mp hx).imp fun _ q => q.1) (by
      rintro b hb c hc ne ⟨x, xb, xc⟩
      exact hd b.val hb c.val hc (fun e => ne (Subtype.ext e)) ⟨x.val, xb, xc⟩)
    refine ⟨D.val, ⟨r, A, h, T, tc, D.property⟩, fun b hb => ?_⟩
    obtain_dep ⟨u, ua, rfl⟩ := (full a b).mp hb
    obtain_dep ⟨x, hx, unique⟩ := pick u ua
    refine ⟨x.val, hx, ?_⟩
    rintro y ⟨yd, yu⟩
    obtain_dep ⟨v, vu, rfl⟩ := (full u y).mp yu
    exact congrArg Subtype.val (unique v ⟨yd, vu⟩)

end YesMetaZFC.SetTheory.InnerModel
