import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureStep

/-! # 正规单测度超幂的临界点以下

逐点回归函数在大集上为常值。借此精确刻画常值序数类的前驱，
再在背景模型中对实际坍塌图作成员归纳。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal FilterZF
universe u
variable {M : Structure.{u}}

/-- 只对源层已有的、在大集上回归的函数应用正规性。 -/
set_predicate Dj_press_down_d / dj_press_down_m (X κ U) in M :=
  ⟪∀ A f, A ∈ U → f ∈ X → Fn0_d(κ, X, f) →
    (∀ i y, i ∈ A → rd_entry0_sat_l(i, y, f) → y ∈ i) →
    ∃ y V, y ∈ κ ∧ V ∈ U ∧ (∀ i ∈ V, rd_entry0_sat_l(i, y, f))⟫

theorem dj_const_const_l (Z : M.Models ZF) {κ X U R c G p C T B E x y : M.Domain}
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    (hU : Sf_ultra_d X κ U) (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) κ X U R c G p C T)
    (hx : M.mem x X) (hy : M.mem y X)
    (hb : Dj_const_class_d κ p x B) (he : Dj_const_class_d κ p y E) :
    Rd_entry_d B E T ↔ M.mem x y := by
  obtain_dep ⟨g, hg, val⟩ := he
  have fn := h.map.functions g (h.map.projection.input_mem_of_pairMember hg)
  rw [dj_const_member_l Z hr hU.base h hx hb hg]
  constructor
  · rintro ⟨A, hA, spec⟩
    obtain_dep ⟨i, hi⟩ := hU.proper A hA
    have hiκ := hU.base.bounds A hA i hi
    obtain_dep ⟨z, hiz, hxz⟩ := spec i hi
    exact fn.2.2 i hiκ z (fn.bound_l hiz).2 y hy hiz (val i hiκ) ▸ hxz
  · exact fun hxy => ⟨κ, hU.base.top, fun i hi => ⟨y, val i hi, hxy⟩⟩

theorem dj_regressive_class_l (Z : M.Models ZF) {κ X U G p C A f B : M.Domain}
    (tX : M.TransitiveSet X) (cX : Rd_closed_d X) (hκ : M.mem κ X)
    (hU : Base_d κ U) (hn : Dj_press_down_d X κ U)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d κ X f)
    (h : Rp_map_d (kp_pair_l (ZF.modelsKP Z)) κ X U G p C)
    (hA : M.mem A U) (hf : Rd_entry_d f B p)
    (reg : ∀ i y, M.mem i A → Rd_entry_d i y f → M.mem y i) :
    ∃ y V, M.mem y κ ∧ M.mem V U ∧ (∀ i, M.mem i V → Rd_entry_d i y f) ∧
      Dj_const_class_d κ p y B := by
  have fG := (hG f).mp (h.projection.input_mem_of_pairMember hf)
  obtain_dep ⟨y, V, hy, hV, val⟩ := hn A f hA fG.1 fG.2 reg
  have hyX := tX κ hκ y hy
  obtain_dep ⟨J, _, g, hg, gy⟩ := dj_const_class_exists_l Z cX hκ hG h hyX
  have e : B = J := (rp_kernel_l (kp_pair_l (ZF.modelsKP Z)) Z.1 hU h hf hg).mpr
    ⟨V, hV, fun i hi => ⟨y, hyX, val i hi, gy i (hU.bounds V hV i hi)⟩⟩
  exact ⟨y, V, hy, hV, val, g, e.symm ▸ hg, gy⟩

theorem dj_ordinal_predecessor_l (Z : M.Models ZF) {κ X U R c G p C T B E x : M.Domain}
    (oκ : M.IsOrdinal κ) (tX : M.TransitiveSet X) (cX : Rd_closed_d X) (hκ : M.mem κ X)
    (hU : Sf_ultra_d X κ U) (hn : Dj_press_down_d X κ U)
    (tails : ∀ x, M.mem x κ → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem x i)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d κ X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) κ X U R c G p C T)
    (hx : M.mem x κ) (he : Dj_const_class_d κ p x E) (hb : Rd_entry_d B E T) :
    ∃ y, M.mem y x ∧ Dj_const_class_d κ p y B := by
  have hxX := tX κ hκ x hx
  obtain_dep ⟨g, hg, gx⟩ := he
  obtain_dep ⟨f, hf⟩ := (h.map.range B).mp (h.code.2.2.2 B E hb).1
  have fG := (hG f).mp (h.map.projection.input_mem_of_pairMember hf)
  have fn := h.map.functions g (h.map.projection.input_mem_of_pairMember hg)
  obtain_dep ⟨A, hA, read⟩ := (h.relation f g B E hf hg).mp hb
  have below i (hi : M.mem i A) y (hiy : Rd_entry_d i y f) : M.mem y x := by
    obtain_dep ⟨z, hz, w, hw, hiz, hiw, hzw⟩ := read i hi
    have hiκ := hU.base.bounds A hA i hi
    have ez := fG.2.2.2 i hiκ z hz y (fG.2.bound_l hiy).2 hiz hiy
    have ew := fn.2.2 i hiκ w hw x hxX hiw (gx i hiκ)
    exact ez ▸ ew ▸ ((hr z w).mp hzw).2.2
  obtain_dep ⟨S, hS, hs⟩ := tails x hx
  obtain_dep ⟨L, hL, hLA, hLS⟩ := hU.base.meet A S hA hS
  obtain_dep ⟨y, V, _, hV, val, hj⟩ := dj_regressive_class_l Z tX cX hκ hU.base hn hG h.map hL hf
    (fun i z hi hiz =>
      (oκ.mem (hU.base.bounds L hL i hi)).transitive x (hs i (hLS i hi)) z (below i (hLA i hi) z hiz))
  obtain_dep ⟨W, hW, wA, wV⟩ := hU.base.meet A V hA hV
  obtain_dep ⟨i, hi⟩ := hU.proper W hW
  exact ⟨y, below i (wA i hi) y (val i (wV i hi)), hj⟩

/-- 任何实际传递坍塌都逐点固定 κ 以下的常值类。 -/
theorem dj_fixed_below_l (Z : M.Models ZF) {κ X U R c G p C T Y F : M.Domain}
    (oκ : M.IsOrdinal κ) (tX : M.TransitiveSet X) (cX : Rd_closed_d X) (hκ : M.mem κ X)
    (hU : Sf_ultra_d X κ U) (hn : Dj_press_down_d X κ U)
    (tails : ∀ x, M.mem x κ → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem x i)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d κ X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) κ X U R c G p C T) (hF : Wc_iso_d C T Y F) :
    ∀ x, M.mem x κ → ∀ B z, Dj_const_class_d κ p x B → Rd_entry_d B z F → x = z := by
  let ρ : Env M 3 := ⟨Fin.cases p (Fin.cases F (fun _ => κ)), fun _ => κ⟩
  let φ : UnarySchema 3 := { code := closedₛ (.imp (.mem .newest (.bound 3))
    (.forallE (.forallE (.imp (.conj (dj_const_class_m (.bound 5) (.bound 3) (.bound 2) (.bound 1))
      (rd_entry0_m (.bound 1) .newest (.bound 4))) (Formula.extensionalEq (.bound 2) .newest))))) }
  have sat x : φ.denote ρ x ↔ (M.mem x κ →
      ∀ B z, Dj_const_class_d κ p x B → Rd_entry_d B z F → x = z) := by
    simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, dj_const_class_sat_l Z.1,
      rd_entry0_sat_l Z.1, Formula.satisfies_extensionalEq_iff_eq Z.1, and_imp]
    rfl
  have step x (ih : ∀ y, M.mem y x → φ.denote ρ y) : φ.denote ρ x := by
    apply (sat x).mpr
    intro hx B z hB hb
    have hxX := tX κ hκ x hx
    have bt := hF.function.bound_l hb
    apply Z.1.eq_of_same_members
    intro y
    constructor
    · intro hy
      have hyκ := oκ.transitive x hx y hy
      obtain_dep ⟨J, hJ, hj⟩ := dj_const_class_exists_l Z cX hκ hG h.map (tX κ hκ y hyκ)
      obtain_dep ⟨w, hw, hjw⟩ := hF.function.2.1 J hJ
      have e := (sat y).mp (ih y hy) hyκ J w hj hjw
      have edge := (dj_const_const_l Z hr hU h (tX κ hκ y hyκ) hxX hj hB).mpr hy
      exact e.symm ▸ (hF.member J hJ B bt.1 w hw z bt.2 hjw hb).mp edge
    · intro hy
      have hyY := hF.transitive z bt.2 y hy
      obtain_dep ⟨J, hJ, hjy⟩ := hF.onto y hyY
      have edge := (hF.member J hJ B bt.1 y hyY z bt.2 hjy hb).mpr hy
      obtain_dep ⟨v, hv, hj⟩ := dj_ordinal_predecessor_l Z oκ tX cX hκ hU hn tails hr hG h hx hB edge
      exact (sat v).mp (ih v hv) (oκ.transitive x hx v hv) J y hj hjy ▸ hv
  intro x
  exact (sat x).mp ((KPi.models_iff_l.mp (ZF.models_kpi_l Z)).2 φ ρ step x)

/-- κ 的任意子集若属于该传递坍塌，则由原层自身的实测纤维重建。 -/
theorem dj_no_new_subsets_l (Z : M.Models ZF) {U a X κ R c G p C T Y F b : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (oκ : M.IsOrdinal κ) (hκ : M.mem κ X)
    (hU : Sf_ultra_d X κ U) (hn : Dj_press_down_d X κ U)
    (tails : ∀ x, M.mem x κ → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem x i)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d κ X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) κ X U R c G p C T) (hF : Wc_iso_d C T Y F)
    (hb : M.mem b Y) (sub : M.MemberSubset b κ) : M.mem b X := by
  let K := ZF.models_kpi_l Z
  have tx := ja_value_trans_l K hX
  have cx := (ja_value_closed_l K oa hX).1
  have fixed := dj_fixed_below_l Z oκ tx cx hκ hU hn tails hr hG h hF
  obtain_dep ⟨B, hB, hb⟩ := hF.onto b hb
  obtain_dep ⟨f, hf⟩ := (h.map.range B).mp hB
  obtain_dep ⟨A, hA, spec⟩ := dj_collapsed_trace_l Z oa hX hκ hκ hU hr hG h hF hf hb
  have e : A = b := by
    apply Z.1.eq_of_same_members
    intro y
    constructor
    · intro hy
      obtain_dep ⟨hyk, J, z, hj, hz, hzb⟩ := (spec y).mp hy
      exact (fixed y hyk J z hj hz).symm ▸ hzb
    · intro hy
      have hyk := sub y hy
      obtain_dep ⟨J, hJ, hj⟩ := dj_const_class_exists_l Z cx hκ hG h.map (tx κ hκ y hyk)
      obtain_dep ⟨z, _, hz⟩ := hF.function.2.1 J hJ
      exact (spec y).mpr ⟨hyk, J, z, hj, hz, fixed y hyk J z hj hz ▸ hy⟩
  exact e ▸ hA

/-- 旧 κ 子集由截断函数代表。取 b=κ 时，代表元逐点是恒等函数。 -/
theorem dj_clip_collapse_l (Z : M.Models ZF) {U a X κ R c G p C T Y F b : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (oκ : M.IsOrdinal κ) (hκ : M.mem κ X)
    (hU : Sf_ultra_d X κ U) (hn : Dj_press_down_d X κ U)
    (tails : ∀ x, M.mem x κ → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem x i)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d κ X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) κ X U R c G p C T) (hF : Wc_iso_d C T Y F)
    (hb : M.mem b X) (sub : M.MemberSubset b κ) :
    ∃ f B, (∀ i v, Rd_entry_d i v f ↔ M.mem i κ ∧ (∀ t, M.mem t v ↔ M.mem t b ∧ M.mem t i)) ∧
      Rd_entry_d f B p ∧ Rd_entry_d B b F := by
  let K := ZF.models_kpi_l Z
  have tx := ja_value_trans_l K hX
  have cx := (ja_value_closed_l K oa hX).1
  have fixed := dj_fixed_below_l Z oκ tx cx hκ hU hn tails hr hG h hF
  obtain_dep ⟨f, hf, fn, clip⟩ := ja_clip_l Z oa hX hκ hb
  obtain_dep ⟨B, hB, hp⟩ := h.map.projection.2.2 f ((hG f).mpr ⟨hf, fn⟩)
  obtain_dep ⟨z, hz, hzF⟩ := hF.function.2.1 B hB
  have eq : z = b := by
    apply Z.1.eq_of_same_members
    intro y
    constructor
    · intro hy
      have hyY := hF.transitive z hz y hy
      obtain_dep ⟨J, hJ, hyF⟩ := hF.onto y hyY
      obtain_dep ⟨g, hg⟩ := (h.map.range J).mp hJ
      have edge := (hF.member J hJ B hB y hyY z hz hyF hzF).mpr hy
      obtain_dep ⟨A, hA, spec⟩ := (h.relation g f J B hg hp).mp edge
      have gn := h.map.functions g (h.map.projection.input_mem_of_pairMember hg)
      have memClip i t (hi : M.mem i A) (hit : Rd_entry_d i t g) : M.mem t b ∧ M.mem t i := by
        obtain_dep ⟨u, hu, v, _, hiu, hiv, huv⟩ := spec i hi
        have e := gn.2.2 i (gn.bound_l hit).1 u hu t (gn.bound_l hit).2 hiu hit
        exact e ▸ (((clip i v).mp hiv).2 u).mp ((hr u v).mp huv).2.2
      obtain_dep ⟨t, V, ht, hV, val, hj⟩ := dj_regressive_class_l Z tx cx hκ hU.base hn hG h.map hA hg
        (fun i t hi hit => (memClip i t hi hit).2)
      obtain_dep ⟨W, hW, wA, wV⟩ := hU.base.meet A V hA hV
      obtain_dep ⟨i, hi⟩ := hU.proper W hW
      exact fixed t ht J y hj hyF ▸ (memClip i t (wA i hi) (val i (wV i hi))).1
    · intro hy
      have hyκ := sub y hy
      have hyX := tx κ hκ y hyκ
      obtain_dep ⟨J, hJ, hj⟩ := dj_const_class_exists_l Z cx hκ hG h.map hyX
      obtain_dep ⟨w, hw, hwF⟩ := hF.function.2.1 J hJ
      obtain_dep ⟨A, hA, ht⟩ := tails y hyκ
      have edge := (dj_const_member_l Z hr hU.base h hyX hj hp).mpr ⟨A, hA, fun i hi => by
        obtain_dep ⟨v, _, hiv⟩ := fn.2.1 i (hU.base.bounds A hA i hi)
        exact ⟨v, hiv, (((clip i v).mp hiv).2 y).mpr ⟨hy, ht i hi⟩⟩⟩
      exact (fixed y hyκ J w hj hwF).symm ▸ (hF.member J hJ B hB w hw z hz hwF hzF).mp edge
  exact ⟨f, B, clip, hp, eq ▸ hzF⟩

/-- 单步坍塌在 κ 上与原 Jensen 层拥有完全相同的子集。 -/
theorem dj_preserve_subsets_l (Z : M.Models ZF) {U a X κ R c G p C T Y F b : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (oκ : M.IsOrdinal κ) (hκ : M.mem κ X)
    (hU : Sf_ultra_d X κ U) (hn : Dj_press_down_d X κ U)
    (tails : ∀ x, M.mem x κ → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem x i)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d κ X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) κ X U R c G p C T) (hF : Wc_iso_d C T Y F)
    (sub : M.MemberSubset b κ) : M.mem b X ↔ M.mem b Y := by
  refine ⟨fun hb => ?_, fun hb => dj_no_new_subsets_l Z oa hX oκ hκ hU hn tails hr hG h hF hb sub⟩
  obtain_dep ⟨_, B, _, _, hB⟩ := dj_clip_collapse_l Z oa hX oκ hκ hU hn tails hr hG h hF hb sub
  exact (hF.function.bound_l hB).2

/-- 恒等类坍塌为 κ，并严格落在常值 κ 的坍塌像之内。 -/
theorem dj_seed_l (Z : M.Models ZF) {U a X κ R c G p C T Y F : M.Domain}
    (oa : M.IsOrdinal a) (hX : Ja_value_d U a X) (oκ : M.IsOrdinal κ) (hκ : M.mem κ X)
    (hU : Sf_ultra_d X κ U) (hn : Dj_press_down_d X κ U)
    (tails : ∀ x, M.mem x κ → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem x i)
    (hr : ∀ x y, Rd_entry_d x y R ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    (hG : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d κ X f)
    (h : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) κ X U R c G p C T) (hF : Wc_iso_d C T Y F) :
    ∃ f B J z, (∀ i v, Rd_entry_d i v f ↔ M.mem i κ ∧ v = i) ∧ Rd_entry_d f B p ∧
      Rd_entry_d B κ F ∧ Dj_const_class_d κ p κ J ∧ Rd_entry_d J z F ∧ M.mem κ z := by
  let K := ZF.models_kpi_l Z
  have cx := (ja_value_closed_l K oa hX).1
  have tx := ja_value_trans_l K hX
  obtain_dep ⟨f, B, clip, hf, hB⟩ := dj_clip_collapse_l Z oa hX oκ hκ hU hn tails hr hG h hF hκ (fun _ h => h)
  have idVal i v : Rd_entry_d i v f ↔ M.mem i κ ∧ v = i := by
    refine (clip i v).trans (and_congr_right fun hi => ?_)
    exact ⟨fun hv => Z.1.eq_of_same_members v i (fun t => (hv t).trans
      ⟨And.right, fun ht => ⟨oκ.transitive i hi t ht, ht⟩⟩),
      fun e t => ⟨fun ht => ⟨oκ.transitive i hi t (e ▸ ht), e ▸ ht⟩,
        fun ht => e.symm ▸ ht.2⟩⟩
  obtain_dep ⟨J, hJ, g, hg, val⟩ := dj_const_class_exists_l Z cx hκ hG h.map hκ
  obtain_dep ⟨z, hz, hJz⟩ := hF.function.2.1 J hJ
  have edge := (h.relation f g B J hf hg).mpr ⟨κ, hU.base.top, fun i hi => ⟨i, tx κ hκ i hi,
    κ, hκ, (idVal i i).mpr ⟨hi, rfl⟩, val i hi, (hr i κ).mpr ⟨tx κ hκ i hi, hκ, hi⟩⟩⟩
  exact ⟨f, B, J, z, idVal, hf, hB, ⟨g, hg, val⟩, hJz,
    (hF.member B (hF.function.bound_l hB).1 J hJ κ (hF.function.bound_l hB).2 z hz hB hJz).mp edge⟩

end YesMetaZFC.SetTheory.InnerModel
