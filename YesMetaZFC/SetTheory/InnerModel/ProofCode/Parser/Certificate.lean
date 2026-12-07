import YesMetaZFC.SetTheory.InnerModel.ProofCode.Order.Table
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_Step
/-! # 有界构造树的实际内部语法检查器

P_T(n) 在 T 内收取所有叶码，以及子码已进入某个 P_T(m)、m∈n 的运算码。
检查器只检查语法，不调用 J 求值。每一步都是 Δ₀ 分离，递归算子对任意输入图总定义。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def Pg_gen_d (T V c : M.Domain) : Prop :=
  (∃ a, M.mem a T ∧ Pc_leaf_d T c a ∧ M.IsOrdinal a) ∨
    ∃ k a, M.mem a T ∧ ∃ b, M.mem b T ∧ ∃ d, M.mem d T ∧
      Pc_node_d k T c a b d ∧ M.mem a V ∧ M.mem b V ∧ M.mem d V

variable (hKP : M.Models KP) in
set_predicate Pg_gen_menu_d / pg_gen_m (T V c) in M using hKP, hKP.1 satisfies pg_gen_read_l :=
  ⟪(∃ a ∈ T, pc_leaf_sat_l(T, c, a) ∧ KP.ord0_sat_l(a)) ∨
    (⋁ˡ k ∈ rd_menu_l, ∃ a ∈ T, ∃ b ∈ T, ∃ d ∈ T, pc_node_sat_l[k] (T, c, a, b, d) ∧ a ∈ V ∧ b ∈ V ∧ d ∈ V)⟫

theorem pg_gen_delta_l {n} (T V c : Term n) : (pg_gen_m T V c).IsDelta0 :=
  .disj (.existsMem _ (.conj (pc_leaf_delta_l ..) (KP.ord0_delta_l _)))
    (rd_any_delta_l _ _ (fun _ => .existsMem _ (.existsMem _ (.existsMem _ (.conj (pc_node_delta_l ..)
      (.conj (.mem _ _) (.conj (.mem _ _) (.mem _ _))))))))
theorem pg_gen_sat_l (hKP : M.Models KP) {n} (ρ : Env M n) (T V c : Term n) :
    Formula.satisfies ρ (pg_gen_m T V c) ↔ Pg_gen_d (T.eval ρ) (V.eval ρ) (c.eval ρ) := by
  rw [pg_gen_read_l hKP, Pg_gen_menu_d, Pg_gen_d]
  exact or_congr Iff.rfl ⟨fun ⟨k, _, h⟩ => ⟨k, h⟩, fun ⟨k, h⟩ => ⟨k, rd_menu_mem_l k, h⟩⟩

noncomputable def Pg_slice_d (T V Y : M.Domain) : Prop := ∀ c, M.mem c Y ↔ M.mem c T ∧ Pg_gen_d T V c
set_predicate Pg_slice_bounds_d / pg_slice_m (T V Y) in M satisfies pg_slice_read_l :=
  ⟪Y ⊆ T ∧ (∀ x ∈ T, x ∈ Y ↔ pg_gen_sat_l(T, V, x))⟫
theorem pg_slice_delta_l {n} (T V Y : Term n) : (pg_slice_m T V Y).IsDelta0 :=
  .conj (.atom _ _ _) (.forallMem _ (.iff (.mem _ _) (pg_gen_delta_l ..)))
theorem pg_slice_sat_l (hKP : M.Models KP) {n} (ρ : Env M n) (T V Y : Term n) :
    Formula.satisfies ρ (pg_slice_m T V Y) ↔ Pg_slice_d (T.eval ρ) (V.eval ρ) (Y.eval ρ) := by
  simp only [pg_slice_m, Formula.satisfies_conj_iff, Formula.satisfies_subset_iff,
    Formula.satisfies_forallMem_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff, pg_gen_sat_l hKP,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  exact ⟨fun ⟨hs, h⟩ c => ⟨fun hc => ⟨hs c hc, (h c (hs c hc)).mp hc⟩, fun hc => (h c hc.1).mpr hc.2⟩,
    fun h => ⟨fun c hc => ((h c).mp hc).1, fun c hc => (h c).trans ⟨And.right, fun hg => ⟨hc, hg⟩⟩⟩⟩

noncomputable def pg_op_s : S1_binary 1 where
  -- 先取 R=ran(F)、V=⋃R，再从 T 中分离满足一步语法规则的码。
  matrix := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] Formula.existsMem .newest (Formula.existsMem (.bound 1)
      (.conj (rd_graph_m .range (.bound 4) (.bound 4) (.bound 4) (.bound 1))
        (.conj (rd_graph_m .union (.bound 1) (.bound 1) (.bound 1) .newest) (pg_slice_m (.bound 5) .newest (.bound 3)))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_graph_delta_l ..) (.conj (rd_graph_delta_l ..) (pg_slice_delta_l ..)))) }

theorem pg_op_sat_l (hKP : M.Models KP) (T F Y : M.Domain) :
    pg_op_s.schema.denote (rd_seed_env_l T) F Y ↔
      ∃ R V, Rd_fun_d .range F F F R ∧ Rd_fun_d .union R R R V ∧ Pg_slice_d T V Y := by
  rw [S1_binary.sat_l]
  simp only [schema_read, pg_op_s, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, rd_graph_sat_l hKP, pg_slice_sat_l hKP]
  change (∃ K R, M.mem R K ∧ ∃ V, M.mem V K ∧ _) ↔ _
  refine ⟨fun ⟨_, R, _, V, _, hr, hv, hy⟩ => ⟨R, V, hr, hv, hy⟩, ?_⟩
  rintro ⟨R, V, hr, hv, hy⟩
  obtain_dep ⟨K, hk⟩ := KP.exists_pair hKP R V
  exact_pack ⟨K, R, (hk R).mpr (Or.inl rfl), V, (hk V).mpr (Or.inr rfl), hr, hv, hy⟩

theorem pg_op_total_l (hKP : M.Models KP) (T F : M.Domain) : ∃ Y, pg_op_s.schema.denote (rd_seed_env_l T) F Y := by
  obtain_dep ⟨R, hr⟩ := rd_fun_exists_l hKP .range F F F
  obtain_dep ⟨V, hv⟩ := rd_fun_exists_l hKP .union R R R
  let φ : Delta0UnarySchema 2 := { code := closedₛ pg_gen_m (.bound 2) (.bound 1) .newest, delta0 := deltaₛ pg_gen_delta_l .. }
  let ρ := (rd_seed_env_l T).push V
  obtain_dep ⟨Y, hy⟩ := KP.separation_exists_d hKP φ ρ T
  exact ⟨Y, (pg_op_sat_l hKP T F Y).mpr ⟨R, V, hr, hv,
    fun c => (hy c).trans (and_congr_right fun _ => readₛ pg_gen_sat_l hKP _ _ _ _)⟩⟩

theorem pg_op_unique_l (hKP : M.Models KP) (T F Y Z : M.Domain)
    (hy : pg_op_s.schema.denote (rd_seed_env_l T) F Y) (hz : pg_op_s.schema.denote (rd_seed_env_l T) F Z) : Y = Z := by
  obtain_dep ⟨R, V, hr, hv, hy⟩ := (pg_op_sat_l hKP T F Y).mp hy
  obtain_dep ⟨S, W, hs, hw, hz⟩ := (pg_op_sat_l hKP T F Z).mp hz
  have he := rd_fun_unique_l hKP.1 hr hs; subst S
  have he := rd_fun_unique_l hKP.1 hv hw; subst W
  exact hKP.1.eq_of_same_members Y Z (fun c => (hy c).trans (hz c).symm)

noncomputable def Pg_level_d (T n Y : M.Domain) : Prop := Rc_value_d pg_op_s (rd_seed_env_l T) n Y
set_predicate Pg_level_syntax_d / pg_level_m (T h Y) in M satisfies pg_level_anchor_read_l :=
  ⟪binary_pred_anchor_l[(rc_value_s pg_op_s).schema] (constₛ(1,T), h, Y, T)⟫
theorem pg_level_sat_l (hE : Extensional M) {n} (ρ : Env M n) (T h Y : Term n) :
    Formula.satisfies ρ (pg_level_m T h Y) ↔ Pg_level_d (T.eval ρ) (h.eval ρ) (Y.eval ρ) := by
  rw [pg_level_m, binary_pred_sat_l]
  apply Iff.trans ?_ (rc_value_sat_l hE pg_op_s (rd_seed_env_l (T.eval ρ)) (h.eval ρ) (Y.eval ρ))
  rfl

theorem pg_level_exists_l (hM : M.Models KPi) (T n : M.Domain) : ∃ Y, Pg_level_d T n Y :=
  rc_value_exists_l hM _ _ (pg_op_total_l (KPi.models_iff_l.mp hM).1 T) (pg_op_unique_l (KPi.models_iff_l.mp hM).1 T) n
theorem pg_level_unique_l (hM : M.Models KPi) {T n Y Z : M.Domain} (hy : Pg_level_d T n Y) (hz : Pg_level_d T n Z) : Y = Z :=
  rc_value_unique_l hM _ _ (pg_op_unique_l (KPi.models_iff_l.mp hM).1 T) hy hz

theorem pg_level_equation_l (hM : M.Models KPi) {T n Y : M.Domain} (hy : Pg_level_d T n Y) :
    ∃ V, Pg_slice_d T V Y ∧ ∀ c, M.mem c V ↔ ∃ m, M.mem m n ∧ ∃ Z, Pg_level_d T m Z ∧ M.mem c Z := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨G, _, hop, hg⟩ := rc_value_equation_l hM pg_op_s (rd_seed_env_l T) (pg_op_unique_l hKP T) hy
  obtain_dep ⟨R, V, hr, hv, hy⟩ := (pg_op_sat_l hKP T G Y).mp hop
  refine ⟨V, hy, fun c => ?_⟩
  rw [hv c]
  change (∃ Z, M.mem Z R ∧ M.mem c Z) ↔ _
  exact ⟨fun ⟨Z, hz, hc⟩ => ((hr Z).mp hz).elim (fun m hm => ⟨m, ((hg m Z).mp hm).1, Z, ((hg m Z).mp hm).2, hc⟩),
    fun ⟨m, hm, Z, hz, hc⟩ => ⟨Z, (hr Z).mpr ⟨m, (hg m Z).mpr ⟨hm, hz⟩⟩, hc⟩⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Step

section _merged_1_Certificate
/-! # 在给定内部高度重建语法证书 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem ps_step_mono_l {T U F G h c : M.Domain} (ht : M.MemberSubset T U) (hf : M.MemberSubset F G) :
    Ps_step_d T F h c → Ps_step_d U G h c := by
  have read {a} : Ps_read_d F h a → Ps_read_d G h a := fun ⟨n, hn, p, hp, hpf⟩ => ⟨n, hn, p, hp, hf p hpf⟩
  rintro (⟨a, ha, hc, ho⟩ | ⟨k, a, ha, b, hb, d, hd, hc, h1, h2, h3⟩)
  · exact Or.inl ⟨a, ht a ha, po_leaf_mono_l ht hc, ho⟩
  · exact Or.inr ⟨k, a, ht a ha, b, ht b hb, d, ht d hd, po_node_mono_l ht hc, read h1, read h2, read h3⟩

theorem ps_extend_l (hM : M.Models KPi) {A T F h c : M.Domain}
    (hf : Ps_cert_d F A) (hn : KP.N0_d h) (hs : Ps_step_d T F h c) : Ps_rank_d h c := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨p, hp⟩ := (kp_pair_l hKP).total h c
  obtain_dep ⟨G, hg⟩ := KP.exists_insert hKP F p
  obtain_dep ⟨U, hu, hU⟩ := pc_cover_l hM [A, T, G, h, c]
  have ai := hu A (hU A (by simp))
  have ti := hu T (hU T (by simp))
  have fi : M.MemberSubset F G := fun r hr => (hg r).mpr (Or.inl hr)
  refine_pack ⟨U, G, ⟨hu, hU G (by simp), ?_⟩, p, hp, (hg p).mpr (Or.inr rfl)⟩
  intro r hr
  rcases (hg r).mp hr with hr | rfl
  · obtain_dep ⟨n, hn, d, hd, he, ho, hr⟩ := hf.row r hr
    exact_pack ⟨n, ai n hn, d, ai d hd, he, ho, ps_step_mono_l ai fi hr⟩
  · exact_pack ⟨h, hU h (by simp), c, hU c (by simp), hp, hn, ps_step_mono_l ti fi hs⟩

theorem ps_leaf_rank_l (hM : M.Models KPi) {h T c a : M.Domain} (hh : KP.N0_d h)
    (hc : Pc_leaf_d T c a) (ha : M.IsOrdinal a) : Ps_rank_d h c := by
  obtain_dep ⟨F, he⟩ := KP.exists_empty (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨U, hu, hU⟩ := pc_cover_l hM [F, T, a]
  exact ps_extend_l hM ⟨hu, hU F (by simp), fun r hr => (he r hr).elim⟩ hh
    (Or.inl ⟨a, hU a (by simp), po_leaf_mono_l (hu T (hU T (by simp))) hc, ha⟩)

theorem ps_node_rank_l (hM : M.Models KPi) {h T c a b d : M.Domain} {k} (hh : KP.N0_d h)
    (hc : Pc_node_d k T c a b d) (ha : ∃ i, M.mem i h ∧ Ps_rank_d i a)
    (hb : ∃ j, M.mem j h ∧ Ps_rank_d j b) (hd : ∃ l, M.mem l h ∧ Ps_rank_d l d) : Ps_rank_d h c := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨i, hi, A, F, hf, ha⟩ := ha
  obtain_dep ⟨j, hj, B, G, hg, hb⟩ := hb
  obtain_dep ⟨l, hl, C, H, hhf, hd⟩ := hd
  obtain_dep ⟨E, he⟩ := KP.exists_unionOfTwo hKP F G
  obtain_dep ⟨D, hD⟩ := KP.exists_unionOfTwo hKP E H
  have fi : M.MemberSubset F D := fun r hr => (hD r).mpr (Or.inl ((he r).mpr (Or.inl hr)))
  have gi : M.MemberSubset G D := fun r hr => (hD r).mpr (Or.inl ((he r).mpr (Or.inr hr)))
  have hi' : M.MemberSubset H D := fun r hr => (hD r).mpr (Or.inr hr)
  obtain_dep ⟨U, hu, hU⟩ := pc_cover_l hM [A, B, C, T, D, a, b, d]
  have old {V W} (hf : Ps_cert_d V W) (hw : M.MemberSubset W U) (hf' : M.MemberSubset V D) (r : M.Domain) (hr : M.mem r V) :
      ∃ n, M.mem n U ∧ ∃ c, M.mem c U ∧ KPair_d M r n c ∧ KP.N0_d n ∧ Ps_step_d U D n c := by
    obtain_dep ⟨n, hn, c, hc, hp, ho, hs⟩ := hf.row r hr
    exact_pack ⟨n, hw n hn, c, hw c hc, hp, ho, ps_step_mono_l hw hf' hs⟩
  have cert : Ps_cert_d D U := ⟨hu, hU D (by simp), fun r hr =>
    ((hD r).mp hr).elim (fun hr => ((he r).mp hr).elim
      (old hf (hu A (hU A (by simp))) fi r) (old hg (hu B (hU B (by simp))) gi r))
      (old hhf (hu C (hU C (by simp))) hi' r)⟩
  have read {V n x} (hv : M.MemberSubset V D) (hn : M.mem n h) (hx : Rd_entry_d n x V) : Ps_read_d D h x :=
    ⟨n, hn, hx.elim fun p hp => ⟨p, hp.1, hv p hp.2⟩⟩
  exact ps_extend_l hM cert hh (Or.inr ⟨k, a, hU a (by simp), b, hU b (by simp), d, hU d (by simp),
    po_node_mono_l (hu T (hU T (by simp))) hc, read fi hi ha, read gi hj hb, read hi' hl hd⟩)

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Certificate
