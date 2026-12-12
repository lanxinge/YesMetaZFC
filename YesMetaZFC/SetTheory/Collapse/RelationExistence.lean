import YesMetaZFC.SetTheory.Collapse.RelationSyntax
import YesMetaZFC.SetTheory.InnerModel.Recursion.FunctionGraph

section _merged_0_RelationRecursion
/-! # 内部关系坍塌的唯一性与部分图装配

对原公式作关系归纳，先证明任意两个部分解相容。其后收集图可取并，并能添加
当前节点的像；全部证书仍是模型中的集合。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hE : Extensional M) (sep : Sep_schema_d M) {X R : M.Domain} (hw : Wf_rel_d X R)
include hE sep hw

theorem wc_value_unique_l {a x y} (hx : Wc_value_d X R a x) (hy : Wc_value_d X R a y) : x = y := by
  let ρ : Env M 2 := (⟨fun _ => X, fun _ => X⟩ : Env M 1).push R
  let φ : UnarySchema 2 := {
    code := closedₛ .forallE (.forallE (.imp
      (.conj (wc_value_m (.bound 4) (.bound 3) (.bound 2) (.bound 1))
        (wc_value_m (.bound 4) (.bound 3) (.bound 2) .newest))
      (Formula.extensionalEq (.bound 1) .newest))) }
  have hφ a : φ.denote ρ a ↔ ∀ x y, Wc_value_d X R a x ∧ Wc_value_d X R a y → x = y := by
    simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_conj_iff, wc_value_sat_l hE, Formula.satisfies_extensionalEq_iff_eq hE]
    rfl
  have hall := wf_rel_ind_sep_l sep hw φ ρ (fun a _ ih => (hφ a).mpr (by
    rintro x y ⟨⟨F, hF, hax⟩, ⟨G, hG, hay⟩⟩
    have sub {F G x y} (hF : Wc_graph_d X R F) (hG : Wc_graph_d X R G)
        (hax : Rd_entry_d a x F) (hay : Rd_entry_d a y G) : M.MemberSubset x y := by
      intro z hz
      obtain_dep ⟨b, hb, hba, hbz⟩ := ((hF.2 a x hax).2.2 z).mp hz
      obtain_dep ⟨t, hbt⟩ := (hG.2 a y hay).2.1 b hb hba
      have he := (hφ b).mp (ih b hb hba) z t ⟨⟨F, hF, hbz⟩, ⟨G, hG, hbt⟩⟩
      exact he.symm ▸ ((hG.2 a y hay).2.2 t).mpr ⟨b, hb, hba, hbt⟩
    exact hE.eq_of_same_members x y (fun z => ⟨sub hF hG hax hay z, sub hG hF hay hax z⟩)))
  have ha := hx.elim fun F h => (h.1.2 a x h.2).1
  exact (hφ a).mp (hall a ha) x y ⟨hx, hy⟩

theorem wc_value_equation_l {a x} (hx : Wc_value_d X R a x) (y) :
    M.mem y x ↔ ∃ b, M.mem b X ∧ Rd_entry_d b a R ∧ Wc_value_d X R b y := by
  obtain_dep ⟨F, hF, hax⟩ := hx
  constructor
  · intro hy
    obtain_dep ⟨b, hb, hba, hby⟩ := ((hF.2 a x hax).2.2 y).mp hy
    exact_pack ⟨b, hb, hba, F, hF, hby⟩
  · rintro ⟨b, hb, hba, hy⟩
    obtain_dep ⟨z, hbz⟩ := (hF.2 a x hax).2.1 b hb hba
    exact wc_value_unique_l hE sep hw ⟨F, hF, hbz⟩ hy ▸
      ((hF.2 a x hax).2.2 z).mpr ⟨b, hb, hba, hbz⟩

omit hE sep hw in
theorem wc_union_entry_l {C F : M.Domain} (hF : M.IsUnionOf F C) (a x) :
    Rd_entry_d a x F ↔ ∃ G, M.mem G C ∧ Rd_entry_d a x G :=
  ⟨fun ⟨p, hp, hpF⟩ => ((hF p).mp hpF).elim fun G h => ⟨G, h.1, p, hp, h.2⟩,
    fun ⟨G, hG, p, hp, hpG⟩ => ⟨p, hp, (hF p).mpr ⟨G, hG, hpG⟩⟩⟩

theorem wc_union_l {C F} (hC : ∀ G, M.mem G C → Wc_graph_d X R G) (hF : M.IsUnionOf F C) :
    Wc_graph_d X R F := by
  refine ⟨fun p hp => ((hF p).mp hp).elim fun G h => (hC G h.1).1 p h.2, ?_⟩
  intro a x hax
  obtain_dep ⟨G, hG, hax⟩ := (wc_union_entry_l hF a x).mp hax
  have hg := hC G hG
  have step := (hg.2 a x hax).2
  refine ⟨(hg.2 a x hax).1, ?_, fun y => ?_⟩
  · intro b hb hba
    obtain_dep ⟨y, hby⟩ := step.1 b hb hba
    exact ⟨y, (wc_union_entry_l hF b y).mpr ⟨G, hG, hby⟩⟩
  · constructor
    · intro hy
      obtain_dep ⟨b, hb, hba, hby⟩ := (step.2 y).mp hy
      exact ⟨b, hb, hba, (wc_union_entry_l hF b y).mpr ⟨G, hG, hby⟩⟩
    · rintro ⟨b, hb, hba, hby⟩
      obtain_dep ⟨H, hH, hby⟩ := (wc_union_entry_l hF b y).mp hby
      obtain_dep ⟨z, hbz⟩ := step.1 b hb hba
      exact wc_value_unique_l hE sep hw ⟨G, hg, hbz⟩ ⟨H, hC H hH, hby⟩ ▸
        (step.2 z).mpr ⟨b, hb, hba, hbz⟩

omit hE in
theorem wc_adjoin_l (kp : M.Models KP) {F a x} (hF : Wc_graph_d X R F) (ha : M.mem a X)
    (hx : Wc_step_d X R F a x) {p G} (hp : KPair_d M p a x)
    (hG : ∀ q, M.mem q G ↔ M.mem q F ∨ q = p) :
    Wc_graph_d X R G ∧ Rd_entry_d a x G := by
  have hg b y : Rd_entry_d b y G ↔ Rd_entry_d b y F ∨ (b = a ∧ y = x) := by
    constructor
    · rintro ⟨q, hq, hqG⟩
      rcases (hG q).mp hqG with hqF | rfl
      · exact Or.inl ⟨q, hq, hqF⟩
      · exact Or.inr (kpair_injective_l M hq hp)
    · rintro (⟨q, hq, hqF⟩ | ⟨rfl, rfl⟩)
      · exact ⟨q, hq, (hG q).mpr (Or.inl hqF)⟩
      · exact ⟨p, hp, (hG p).mpr (Or.inr rfl)⟩
  have agree {b y z} (hy : Rd_entry_d b y G) (hz : Rd_entry_d b z F) : y = z := by
    rcases (hg b y).mp hy with hy | ⟨rfl, rfl⟩
    · exact wc_value_unique_l kp.1 sep hw ⟨F, hF, hy⟩ ⟨F, hF, hz⟩
    · exact kp.1.eq_of_same_members y z (fun t => (hx.2 t).trans ((hF.2 b z hz).2.2 t).symm)
  have step {b y} (hy : Wc_step_d X R F b y) : Wc_step_d X R G b y := by
    refine ⟨fun c hc hcb => ?_, fun t => ?_⟩
    · obtain_dep ⟨z, hcz⟩ := hy.1 c hc hcb
      exact ⟨z, (hg c z).mpr (Or.inl hcz)⟩
    · constructor
      · intro ht
        obtain_dep ⟨c, hc, hcb, hct⟩ := (hy.2 t).mp ht
        exact ⟨c, hc, hcb, (hg c t).mpr (Or.inl hct)⟩
      · rintro ⟨c, hc, hcb, hct⟩
        obtain_dep ⟨z, hcz⟩ := hy.1 c hc hcb
        exact (agree hct hcz).symm ▸ (hy.2 z).mpr ⟨c, hc, hcb, hcz⟩
  refine ⟨⟨?_, ?_⟩, (hg a x).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  · intro q hq
    rcases (hG q).mp hq with hq | rfl
    · exact hF.1 q hq
    · exact ⟨a, x, hp⟩
  · intro b y hby
    rcases (hg b y).mp hby with hby | ⟨rfl, rfl⟩
    · exact ⟨(hF.2 b y hby).1, step (hF.2 b y hby).2⟩
    · exact ⟨ha, step hx⟩

end YesMetaZFC.SetTheory
end _merged_0_RelationRecursion

section _merged_1_RelationExistence
/-! # KP 加分离下任意集合良基关系的实际坍塌

收集前驱的部分图、取并并添加下一值，随后把全部规范值收集成总图。
输出值域是传递集合；不要求关系外延，重复节点可坍塌为同一集合。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (kp : M.Models KP) (sep : Sep_schema_d M) {X R : M.Domain}
include kp sep

theorem wc_value_exists_l (hw : Wf_rel_d X R) {a} (ha : M.mem a X) : ∃ x, Wc_value_d X R a x := by
  let ρ : Env M 2 := (⟨fun _ => X, fun _ => X⟩ : Env M 1).push R
  let φ : UnarySchema 2 := { code := closedₛ .existsE (wc_value_m (.bound 3) (.bound 2) (.bound 1) .newest) }
  have hφ a : φ.denote ρ a ↔ ∃ x, Wc_value_d X R a x := by
    simp only [schema_eval, φ, Formula.satisfies_exists_iff, wc_value_sat_l kp.1]; rfl
  apply (hφ a).mp
  refine_balance [wf_rel_ind_sep_l]
  intro a ha ih
  apply (hφ a).mpr
  let δ := ρ.push a
  let pred : Delta0UnarySchema 3 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  obtain_dep ⟨D, hd⟩ := KP.separation_exists_d kp pred δ X
  have hD b : M.mem b D ↔ M.mem b X ∧ Rd_entry_d b a R := by
    simpa only [schema_read, pred, rd_entry0_sat_l kp.1] using! hd b
  let cover : Delta0BinarySchema 2 := {
    code := closedₛ .conj (wc_graph0_m (.bound 3) (.bound 2) .newest) (wc_row_m (.bound 1) .newest),
    delta0 := deltaₛ .conj (wc_graph0_delta_l ..) (wc_row_delta_l ..) }
  have hc b F : cover.toBinarySchema.denote ρ b F ↔ Wc_graph_d X R F ∧ ∃ y, Rd_entry_d b y F := by
    simp only [schema_eval, cover, Formula.satisfies_conj_iff, wc_graph0_sat_l kp.1, wc_row_sat_l kp.1]; rfl
  obtain ⟨C₀, hC₀⟩ := KP.collection_exists_d kp cover ρ D (fun b hb => by
    obtain_dep ⟨x, F, hF, hbx⟩ := (hφ b).mp (ih b ((hD b).mp hb).1 ((hD b).mp hb).2)
    exact ⟨F, (hc b F).mpr ⟨hF, x, hbx⟩⟩)
  let valid : Delta0UnarySchema 2 := {
    code := closedₛ wc_graph0_m (.bound 2) (.bound 1) .newest
    delta0 := deltaₛ wc_graph0_delta_l .. }
  obtain_dep ⟨C, hC'⟩ := KP.separation_exists_d kp valid ρ C₀
  have hC F : M.mem F C ↔ M.mem F C₀ ∧ Wc_graph_d X R F :=
    (hC' F).trans (and_congr_right fun _ => readₛ wc_graph0_sat_l kp.1 (ρ.push F) _ _ _)
  obtain_dep ⟨F, hF⟩ := KP.exists_union kp C
  have hg := wc_union_l kp.1 sep hw (fun G hG => ((hC G).mp hG).2) hF
  have total b (hb : M.mem b X) (hba : Rd_entry_d b a R) : ∃ y, Rd_entry_d b y F := by
    obtain_dep ⟨G, hG, hh⟩ := hC₀ b ((hD b).mpr ⟨hb, hba⟩)
    obtain_dep ⟨hg, y, hby⟩ := (hc b G).mp hh
    exact ⟨y, (wc_union_entry_l hF b y).mpr ⟨G, (hC G).mpr ⟨hG, hg⟩, hby⟩⟩
  obtain_dep ⟨V, hV⟩ := rd_fun_exists_l kp .range F F F
  let η := (ρ.push F).push a
  let image : Delta0UnarySchema 4 := {
    code := closedₛ Formula.existsMem (.bound 4) (.conj (rd_entry0_m .newest (.bound 2) (.bound 4))
      (rd_entry0_m .newest (.bound 1) (.bound 3))),
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) }
  have hi y : image.toUnarySchema.denote η y ↔ ∃ b, M.mem b X ∧ Rd_entry_d b a R ∧ Rd_entry_d b y F := by
    simp only [schema_eval, image, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, rd_entry0_sat_l kp.1]; rfl
  obtain_dep ⟨x, hx⟩ := KP.separation_exists_d kp image η V
  have he y : M.mem y x ↔ ∃ b, M.mem b X ∧ Rd_entry_d b a R ∧ Rd_entry_d b y F :=
    (hx y).trans ((and_congr_right fun _ => hi y).trans
      ⟨And.right, fun ⟨b, hb, hba, hby⟩ => ⟨(hV y).mpr ⟨b, hby⟩, b, hb, hba, hby⟩⟩)
  obtain_dep ⟨p, hp⟩ := (kp_pair_l kp).total a x
  obtain_dep ⟨G, hG⟩ := KP.exists_insert kp F p
  exact ⟨x, G, wc_adjoin_l sep hw kp hg ha ⟨total, he⟩ hp hG⟩

/-- 总坍塌图、精确值域与传递性一次构造，不把其中任何一项作为前提。 -/
theorem wc_collapse_l (hw : Wf_rel_d X R) : ∃ T F, Fn0_d X T F ∧ Wc_graph_d X R F ∧
    (∀ x, M.mem x T ↔ ∃ a, Rd_entry_d a x F) ∧ M.TransitiveSet T := by
  let ρ : Env M 2 := (⟨fun _ => X, fun _ => X⟩ : Env M 1).push R
  let φ : S1_binary 2 := ⟨{
    code := closedₛ .conj (wc_graph0_m (.bound 4) (.bound 3) .newest) (rd_entry0_m (.bound 2) (.bound 1) .newest),
    delta0 := deltaₛ .conj (wc_graph0_delta_l ..) (rd_entry0_delta_l ..) }⟩
  have hφ a x : φ.schema.denote ρ a x ↔ Wc_value_d X R a x := by
    simp only [schema_read, S1_binary.sat_l,φ,Formula.satisfies_conj_iff,wc_graph0_sat_l kp.1,rd_entry0_sat_l kp.1,Wc_value_d]
    rfl
  have total a (ha : M.mem a X) := (wc_value_exists_l kp sep hw ha).imp fun x hx => (hφ a x).mpr hx
  have unique a (_ : M.mem a X) x y hx hy := wc_value_unique_l kp.1 sep hw ((hφ a x).mp hx) ((hφ a y).mp hy)
  obtain_dep ⟨T, hT⟩ := KP.s1_image_l kp φ ρ X total unique
  obtain_dep ⟨F, fn, hf⟩ := s1_function_l kp φ ρ X T total unique (fun a ha x hx => (hT x).mpr ⟨a, ha, hx⟩)
  have entry a x : Rd_entry_d a x F ↔ M.mem a X ∧ Wc_value_d X R a x :=
    (hf a x).trans (and_congr_right fun _ => hφ a x)
  have range x : M.mem x T ↔ ∃ a, Rd_entry_d a x F := (hT x).trans
    (exists_congr fun a => ((and_congr_right fun _ => hφ a x).trans (entry a x).symm))
  refine_pack ⟨T, F, fn, ⟨fun p hp => (fn.1 p hp).elim fun a ha => ha.2.elim fun b hb => ⟨a,b,hb.2⟩, ?_⟩, range, ?_⟩
  · intro a x hax
    obtain_dep ⟨ha, hx⟩ := (entry a x).mp hax
    refine ⟨ha, fun b hb _ => (fn.2.1 b hb).imp fun _ h => h.2, fun y => ?_⟩
    exact (wc_value_equation_l kp.1 sep hw hx y).trans (exists_congr fun b => and_congr_right fun hb =>
      and_congr_right fun _ => ⟨fun hy => (entry b y).mpr ⟨hb, hy⟩, fun hy => ((entry b y).mp hy).2⟩)
  · intro x hx y hy
    obtain_dep ⟨a, hax⟩ := (range x).mp hx
    obtain_dep ⟨b, hb, _, hby⟩ := (wc_value_equation_l kp.1 sep hw ((entry a x).mp hax).2 y).mp hy
    exact (range y).mpr ⟨b, (entry b y).mpr ⟨hb, hby⟩⟩

omit kp sep in
/-- 任意实际全域坍塌图都反映内部良基性，供编码关系与模型间回拉使用。 -/
theorem wf_of_collapse_l (hZF : M.Models ZF) {T F} (fn : Fn0_d X T F) (hg : Wc_graph_d X R F) : Wf_rel_d X R := by
  intro Y hY hn
  let ρ : Env M 1 := ⟨fun _ => F, fun _ => F⟩
  let φ : BinarySchema 1 := { code := closedₛ rd_entry_m (.bound 1) .newest (.bound 2) }
  have hφ a x : φ.denote ρ a x ↔ Rd_entry_d a x F := readₛ rd_entry_sat_l hZF.1 _ _ _ _
  obtain_dep ⟨Z, hZ⟩ := ZF.exists_functionalImageOn hZF φ ρ Y
    (fun a ha => (fn.2.1 a (hY a ha)).imp fun x hx => (hφ a x).mpr hx.2)
    (fun a ha x y hx hy => fn.2.2 a (hY a ha) x (fn.bound_l ((hφ a x).mp hx)).2
      y (fn.bound_l ((hφ a y).mp hy)).2 ((hφ a x).mp hx) ((hφ a y).mp hy))
  obtain_dep ⟨a, ha⟩ := hn
  obtain_dep ⟨x, _, hax⟩ := fn.2.1 a (hY a ha)
  obtain_dep ⟨x, hx, hm⟩ := KP.mem_minimal_exists_d (ZF.modelsKP hZF) ⟨x, (hZ x).mpr ⟨a, ha, (hφ a x).mpr hax⟩⟩
  obtain_dep ⟨a, ha, hax⟩ := (hZ x).mp hx
  refine ⟨a, ha, fun b hb hba => ?_⟩
  obtain_dep ⟨y, _, hby⟩ := fn.2.1 b (hY b hb)
  exact hm y ((hZ y).mpr ⟨b, hb, (hφ b y).mpr hby⟩)
    (((hg.2 a x ((hφ a x).mp hax)).2.2 y).mpr ⟨b, hY b hb, hba, hby⟩)

end YesMetaZFC.SetTheory
end _merged_1_RelationExistence
