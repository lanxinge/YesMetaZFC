import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Name

/-! # 泛型扩张中的函数与地面矩阵双向读回 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

open InnerModel
variable {B R b κ X C p : M.Domain} {U : M.Domain → Prop}
variable {z : M.Models ZF} {e : M.Domain → Name_quot_l M B R B U}
local_alias "E" => extension_l M z B R B U
local_alias "K" => kpair_interpretation_l M z.1 (KP.exists_pair (ZF.modelsKP z))

/-- 名称及其读数限于当前泛型的同一个地面条件以下。 -/
structure Reads (z : M.Models ZF) (U : M.Domain → Prop) (e : M.Domain → Name_quot_l M B R B U)
    (κ X C p : M.Domain) (f : Name_quot_l M B R B U) : Prop where
  rows : Lv_rows_d M B κ X C p
  accepted : U p
  fn : Fn0_d (M := extension_l M z B R B U) (e κ) (e X) f
  entry : ∀ i x, Seen_l M U C i x ↔ Entry_d (extension_l M z B R B U) (e i) (e x) f

set_predicate Lc_edge_d[M] / lc_edge_m (b D C s P) in M :=
  ⟪∃ t ∈ D, check_sat_l(b, t, s) ∧ ∃ i x, kpair_sat_l(t, i, x) ∧ Lc_val_d(C, P, i, x)⟫

namespace World
variable (W : World z B R U b e)
local_alias "K'" => InnerModel.kp_pair_l (ZF.modelsKP W.zf)
include W

/-- 用真值定理得到函数性条件，与规范名的基准取公共加强。 -/
theoremₛ read_l {f : (E).Domain} (fn : Fn0_d (M := E) (e κ) (e X) f) :
    ∃ C p, Reads (B := B) (R := R) z U e κ X C p f := by
  obtain ⟨τ, _, v⟩ := value_name_l f
  obtain ⟨d, s, t, h, cs, ct, a⟩ :=
    fn_name_of_value_l z W.cond W.generic W.chosen e W.ground_l v fn
  obtain ⟨q, m, y, u⟩ := W.order.directed_l W.generic h W.chosen
  have qB := (W.generic.proper _ m).1
  have dB := (W.generic.proper _ h).1
  have g : Fn_name_d M B R B q s t τ := ⟨a.1, a.2.1, a.2.2.1,
    (forces_regular_l W.cond z fn_body_m (fn_env_l s t τ)
      (fn_env_names_l a.1 a.2.1 a.2.2.1)).1 d q dB (W.order.below_l z dB qB y) a.2.2.2⟩
  obtain ⟨C, c, graph⟩ := name_table_l z W.order W.inB (W.order.below_l z W.inB qB u) cs ct g
  refine ⟨C, q, c, m, fn, ?_⟩
  intro i x
  have e' := nentry_truth_l z W.cond W.generic W.chosen v e W.checks i x
  constructor
  · rintro ⟨Q, r, w⟩
    obtain ⟨_, _, _, i', a', x', d', s'⟩ := (graph Q i x).mp w
    exact e'.mp ⟨Q, r, i', x', a', d', s'⟩
  · intro entry
    have ff := fn0_function_l (ZF.modelsKP W.zf) fn
    have hi := (W.member_l κ i).mpr (ff.input_mem_of_pairMember entry)
    have hx := (W.member_l X x).mpr (ff.output_mem_of_pairMember entry)
    obtain ⟨Q, r, i', x', a', d', s'⟩ := e'.mpr entry
    exact ⟨Q, r, (graph Q i x).mpr ⟨(W.generic.proper _ r).1, hi, hx, i', a', x', d', s'⟩⟩

/-- 只用模型自己的规范名称与关系分离构造一幅图，不传入名称存在性。 -/
theoremₛ realize_l (c : Lv_rows_d M B κ X C p) (m : U p) :
    ∃ f, Reads (B := B) (R := R) z U e κ X C p f := by
  letₛ D := ⟪κ × X⟫ using K
  obtain ⟨S, s, n⟩ := check_image_l z W.inB D
  let ρ : Env M 3 := ((⟨fun _ => b, fun _ => b⟩ : Env M 1).push D).push C
  let φ : BinarySchema 3 := {
    code := closedₛ (lc_edge_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
  have sat q P : φ.denote ρ q P ↔ Lc_edge_d M b D C q P :=
    readₛ lc_edge_sat_l z.1 _ _ _ _ _ _
  obtain ⟨τ, hτ, _, edges⟩ := name_comp_l M z φ ρ B S n
  obtain ⟨f, v⟩ := name_value_l (R := R) (z := B) (U := U) hτ
  have graph (a : (E).Domain) : a ∈ f ↔
      ∃ i, M.mem i κ ∧ ∃ x, M.mem x X ∧ Seen_l M U C i x ∧ KPair_d E a (e i) (e x) := by
    constructor
    · intro h
      obtain ⟨q, P, g, hP, r⟩ := (qval_mem_l W.cond z W.generic v).mp h
      obtain ⟨t, tD, w, i, x, xy, v'⟩ := (sat q P).mp ((edges q P).mp g).2.2
      obtain ⟨j, jd, y, yd, hxy⟩ := (hD t).mp tD
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M xy hxy
      have eq := qval_unique_l (W.checks t q w) r
      exact ⟨i, jd, x, yd, ⟨P, hP, v'⟩, eq ▸ image_kpair_l (N := E) e W.full xy⟩
    · rintro ⟨i, hi, x, hx, ⟨P, hP, y⟩, a'⟩
      obtain ⟨t, xy⟩ := K.total i x
      have d := (hD t).mpr ⟨i, hi, x, hx, xy⟩
      obtain ⟨q, qc, _, _⟩ := zf_check_l M z W.inB t
      have en := (edges q P).mpr ⟨(s q).mpr ⟨t, d, qc⟩, (W.generic.proper _ hP).1,
        (sat q P).mpr ⟨t, d, qc, i, x, xy, y⟩⟩
      have eq := kpair_unique_l E W.zf.1 (image_kpair_l (N := E) e W.full xy) a'
      exact (qval_mem_l W.cond z W.generic v).mpr ⟨q, P, en, hP, eq ▸ W.checks t q qc⟩
  have read (i x) : Seen_l M U C i x ↔ Entry_d E (e i) (e x) f := by
    constructor
    · rintro ⟨P, hP, a⟩
      obtain ⟨Q, q, t, u⟩ := W.order.directed_l W.generic hP m
      have y := (W.generic.proper _ q).1
      obtain ⟨hi, hx⟩ := (c.2.2 Q y u).1 i x (c.down (W.generic.proper _ hP).1 y t a)
      obtain ⟨v', k⟩ := (K').total (e i) (e x)
      exact ⟨v', k, (graph _).mpr ⟨i, hi, x, hx, ⟨P, hP, a⟩, k⟩⟩
    · rintro ⟨v', k, h⟩
      obtain ⟨j, _, y, _, u, t⟩ := (graph v').mp h
      obtain ⟨e₁, e₂⟩ := kpair_injective_l E k t
      obtain rfl := W.inj e₁
      obtain rfl := W.inj e₂
      exact u
  refine ⟨f, c, m, ⟨?_, ?_, ?_⟩, read⟩
  · intro a h
    obtain ⟨i, hi, x, hx, _, d⟩ := (graph a).mp h
    exact ⟨e i, (W.member_l _ _).mp hi, e x, (W.member_l _ _).mp hx, d⟩
  · intro a h
    obtain ⟨i, hi, rfl⟩ := (W.full _ _).mp h
    obtain ⟨x, hx, u⟩ := c.seen_total_l W.order W.generic m z i hi
    exact ⟨e x, (W.member_l _ _).mp hx, (read i x).mp u⟩
  · intro a h x m' y n'
    obtain ⟨i, _, rfl⟩ := (W.full _ _).mp h
    obtain ⟨j, _, rfl⟩ := (W.full _ _).mp m'
    obtain ⟨k, _, rfl⟩ := (W.full _ _).mp n'
    exact fun g v' => congrArg e (c.seen_unique_l W.order W.generic m
      ((read _ _).mpr g) ((read _ _).mpr v'))

end World

end YesMetaZFC.Model.Forcing.Internal.Laver
