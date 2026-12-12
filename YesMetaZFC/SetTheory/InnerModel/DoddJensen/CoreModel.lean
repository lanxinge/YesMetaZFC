import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreRank

/-! # 生成鼠模型并类的 ZFC 二分

共同生成元给出基本运算闭性。若某个秩段不能在并类内成集，它所需的
最小生成元形成一个集合，其比较顺序是严格的相对构造类增长顺序，
并且对于整个鼠模型类共尾。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

structure Dj_cofinal_d (k : M.Models KP) (ω V A R : M.Domain) : Prop where
  generators : ∀ s, M.mem s A → ∃ x, M.mem x V ∧ Dj_least_d k ω x s
  order : M.IsSetCodedWellOrder (kp_pair_l k) R A
  compare : ∀ s t, Rd_entry_d s t R ↔ M.mem s A ∧ M.mem t A ∧ Dj_mouse_lt_d k ω s t
  strict : ∀ s t, Rd_entry_d s t R → ∃ x, M.mem x V ∧ Dj_mouse_construct_d t x ∧ ¬ Dj_mouse_construct_d s x
  cofinal : ∀ t, Dj_mouse_code_d k ω t → ∃ s, M.mem s A ∧ Dj_mouse_lt_d k ω t s ∧ ¬ Dj_mouse_construct_d t s
  union : ∀ x, Dj_constructible_d k ω x ↔ ∃ s, M.mem s A ∧ Dj_mouse_construct_d s x

variable (C : M.Models ZFC) {ω : M.Domain}
local_alias "z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP z
local_alias "K₀" => ZF.models_kpi_l z
local_alias "I" => kp_pair_l k
local_alias "N" => dj_model_l z ω

theorem dj_constructible_closed_l (hw : M.IsOmega ω) (g : Rd_sym) {a b c y : M.Domain}
    (ha : Dj_constructible_d k ω a) (hb : Dj_constructible_d k ω b)
    (hc : Dj_constructible_d k ω c) (val : Rd_fun_d g a b c y) : Dj_constructible_d k ω y := by
  classical
  by_cases mouse : ∃ s, Dj_mouse_code_d k ω s
  · obtain_dep ⟨s, m, all⟩ := dj_constructible_common_l C hw mouse (n := 3)
      (Fin.cases a (Fin.cases b (fun _ => c))) (Fin.cases ha (Fin.cases hb (fun _ => hc)))
    obtain_dep ⟨T, tc⟩ := ZF.tc_exists_l I z s
    have inside {x} (h : Dj_mouse_construct_d s x) : Relative.La_d T x := by
      obtain_dep ⟨U, uc, xu⟩ := h
      exact tc_unique_l z.1 uc tc ▸ xu
    exact .inr ⟨s, m, T, tc, Relative.la_closed_l T K₀ g (inside (all 0)) (inside (all 1)) (inside (all 2)) val⟩
  · have pure {x} (h : Dj_constructible_d k ω x) : L_d x :=
      h.elim id (fun ⟨s, m, _⟩ => (mouse ⟨s, m⟩).elim)
    exact .inl (l_closed_l K₀ g (pure ha) (pure hb) (pure hc) val)

theorem dj_core_rank_or_cofinal_l {r V : M.Domain} (hw : M.IsOmega ω) (rank : V_d I r V) :
    (∃ D, Dj_constructible_d k ω D ∧ ∀ x, M.mem x D ↔ M.mem x V ∧ Dj_constructible_d k ω x) ∨
      ∃ A R, Dj_cofinal_d k ω V A R := by
  classical
  by_cases mice : ∃ s, Dj_mouse_code_d k ω s
  case neg =>
    obtain_dep ⟨D, hd, cut⟩ := rc_rank_cut_l z (P := L_d) (fun _ => l_ordinal_l K₀)
      (fun h => l_transitive_l K₀ h) (l_model_zf_l z) rank
    have eq x : L_d x ↔ Dj_constructible_d k ω x :=
      ⟨Or.inl, fun h => h.elim id (fun ⟨s, m, _⟩ => (mice ⟨s, m⟩).elim)⟩
    exact .inl ⟨D, .inl hd, fun x => (cut x).trans (and_congr Iff.rfl (eq x))⟩
  obtain_dep ⟨A, gen, cover⟩ := dj_least_family_l C hw V mice
  have fam s (hs : M.mem s A) : Dj_mouse_code_d k ω s :=
    (gen s hs).elim fun _ h => h.2.1
  by_cases bound : ∃ t, Dj_mouse_code_d k ω t ∧ ∀ s, M.mem s A → Dj_mouse_construct_d t s
  · obtain_dep ⟨t, mt, all⟩ := bound
    obtain_dep ⟨D, dt, cut⟩ := dj_generator_rank_cut_l z t rank
    refine .inl ⟨D, .inr ⟨t, mt, dt⟩, fun x => (cut x).trans (and_congr_right fun xv =>
      ⟨fun xt => .inr ⟨t, mt, xt⟩, fun hx => ?_⟩)⟩
    obtain_dep ⟨s, sa, _, sx, _⟩ := cover x xv hx
    balance [Dj_mouse_construct_d.mono_l z, all]
  obtain_dep ⟨R, order, read⟩ := dj_mouse_wellorder_l C hw fam
  have cofinal t (mt : Dj_mouse_code_d k ω t) :
      ∃ s, M.mem s A ∧ Dj_mouse_lt_d k ω t s ∧ ¬ Dj_mouse_construct_d t s := by
    apply Classical.byContradiction
    intro no
    apply bound
    refine ⟨t, mt, fun s hs => ?_⟩
    rcases dj_mouse_compare_l C hw mt (fam s hs) with rfl | ts | st
    · exact dj_mouse_construct_self_l z _
    · exact Classical.byContradiction fun h => no ⟨s, hs, ts, h⟩
    · exact st.construct_l z hw
  refine .inr ⟨A, R, gen, order, read, ?_, cofinal, ?_⟩
  · intro s t st
    obtain ⟨sa, ta, _⟩ := (read s t).mp st
    obtain_dep ⟨x, xv, _, tx, least⟩ := gen t ta
    refine ⟨x, xv, tx, fun sx => ?_⟩
    rcases least s (fam s sa) sx with rfl | ts
    · exact order.irrefl sa st
    · exact order.irrefl sa (order.trans sa ta sa st ((read t s).mpr ⟨ta, sa, ts⟩))
  · intro x
    refine ⟨fun hx => ?_, fun ⟨s, sa, sx⟩ => .inr ⟨s, fam s sa, sx⟩⟩
    rcases hx with hl | ⟨t, mt, tx⟩
    · obtain_dep ⟨t, mt⟩ := mice
      obtain_dep ⟨s, sa, _⟩ := cofinal t mt
      exact ⟨s, sa, dj_mouse_construct_of_l_l z hl⟩
    · obtain_dep ⟨s, sa, ts, _⟩ := cofinal t mt
      exact ⟨s, sa, ts.nesting_l z hw tx⟩

/-- 并类若未满足 ZFC，单个秩段的最小生成元就足以生成整个类。 -/
theorem dj_model_zfc_or_cofinal_l (hw : M.IsOmega ω) :
    N.Models ZFC ∨ ∃ r V A R, V_d I r V ∧ Dj_cofinal_d k ω V A R := by
  classical
  apply Classical.or_iff_not_imp_right.mpr
  intro no
  let χ : UnarySchema 1 := ⟨closedₛ dj_constructible_m (.bound 1) .newest⟩
  have rc : Rc_def_d (N := N) z Subtype.val ω χ := by
    refine ⟨fun _ _ eq => Subtype.ext eq, ?_, ?_, ?_⟩
    · exact fun x y => ⟨fun h => ⟨⟨y, x.property.transitive_l z h⟩, h, rfl⟩, fun ⟨_, h, eq⟩ => eq ▸ h⟩
    · intro x
      have read : χ.denote ⟨fun _ => ω, fun _ => ω⟩ x ↔ Dj_constructible_d k ω x :=
        readₛ dj_constructible_sat_l k ..
      exact read.trans ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, eq⟩ => eq ▸ y.property⟩
    · intro r V rank
      rcases dj_core_rank_or_cofinal_l C hw rank with ⟨D, hd, cut⟩ | ⟨A, R, h⟩
      · exact ⟨⟨D, hd⟩, fun x => (cut x.val).trans (and_iff_left x.property)⟩
      · exact (no ⟨r, V, A, R, rank, h⟩).elim
  have base : N.Models ZF := Rc_def_d.zf_l (P := Dj_constructible_d k ω)
    (ord := fun _ => dj_constructible_ordinal_l z) rc (fun g _ _ _ ha hb hc _ =>
      dj_constructible_closed_l C hw g ha hb hc)
  refine ⟨base.1, fun s hs => ?_⟩
  cases hs with
  | zf h => exact base.2 _ h
  | choice => exact dj_model_choice_l z ω

end YesMetaZFC.SetTheory.InnerModel
