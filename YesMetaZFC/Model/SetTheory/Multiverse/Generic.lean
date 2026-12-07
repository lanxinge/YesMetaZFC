import YesMetaZFC.Model.Forcing.Applications.Continuum.Independence

/-! # 集合力迫及其地模型生成的脱殊复宇宙

一步扩张保留条件序、泛型和名字商的隶属同构。
沿这条关系正向或逆向走有限步，得到含给定地模型的最小封闭族。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project Model.Forcing.Internal
universe u

/-- 世界只携带集合论结构和 ZFC 模型性。 -/
structure Gm_world_m where
  model : Structure.{u}
  zfc : model.Models ZFC

/-- 无指定参数时的隶属同构。 -/
noncomputable def Mv_iso_d (M : Structure.{u}) (N : Structure.{v}) : Prop :=
  Miso_over_d (A := Empty) M N (fun _ _ => False) (fun _ _ => False)

theorem mv_iso_refl_l (M : Structure.{u}) : Mv_iso_d M M :=
  ⟨id, fun _ _ => Iff.rfl, fun _ _ e => e, fun x => ⟨x, rfl⟩, fun a => a.elim⟩

noncomputable def Gm_step_d (W V : Gm_world_m.{u}) : Prop :=
  ∃ B R z G, Cond_order_d W.model B R z ∧ Generic_d W.model B R z G ∧
    Mv_iso_d (extension_l W.model (ZFC.models_zf_l W.zfc) B R z G) V.model

/-- 同构呈现也表示同一个世界。 -/
inductive Gm_reach_d (W : Gm_world_m.{u}) : Gm_world_m.{u} → Prop
  | root : Gm_reach_d W W
  | copy {U V} : Gm_reach_d W U → Mv_iso_d U.model V.model → Gm_reach_d W V
  | up {U V} : Gm_reach_d W U → Gm_step_d U V → Gm_reach_d W V
  | down {U V} : Gm_reach_d W U → Gm_step_d V U → Gm_reach_d W V

/-- 脱殊复宇宙的最小性。 -/
theorem gm_least_l {W : Gm_world_m.{u}} {C : Gm_world_m.{u} → Prop} (w : C W)
    (copy : ∀ {U V}, C U → Mv_iso_d U.model V.model → C V)
    (up : ∀ {U V}, C U → Gm_step_d U V → C V)
    (down : ∀ {U V}, C U → Gm_step_d V U → C V) {V} (h : Gm_reach_d W V) : C V := by
  induction h with
  | root => exact w
  | copy _ e ih => exact copy ih e
  | up _ e ih => exact up ih e
  | down _ e ih => exact down ih e

/-- 给定泛型即可形成扩张，对地模型的外部基数没有要求。 -/
theorem gm_extension_l (W : Gm_world_m.{u}) {B R z G}
    (O : Cond_order_d W.model B R z) (g : Generic_d W.model B R z G) :
    ∃ V : Gm_world_m.{u}, V.model = extension_l W.model (ZFC.models_zf_l W.zfc) B R z G ∧
      Gm_step_d W V := by
  let V : Gm_world_m := ⟨_, preserves_zfc_l O W.zfc g⟩
  exact_pack ⟨V, rfl, B, R, z, G, O, g, mv_iso_refl_l _⟩

noncomputable def Gm_truth_d (W : Gm_world_m.{u}) (φ : Sentence) : Prop :=
  ∀ V, Gm_reach_d W V → V.model.SatisfiesSentence φ

/-- 同一脱殊复宇宙内有 CH 的两侧见证，并保留它们与原世界的一步关系。 -/
theorem gm_ch_split_l (W : Gm_world_m.{u}) (s : Nat → W.model.Domain) (hs : Function.Surjective s) :
    ∃ U V, Gm_step_d W U ∧ Gm_step_d W V ∧
      U.model.Models (ZFC_CH kpair_convention_l) ∧ V.model.Models (ZFC_not_CH kpair_convention_l) := by
  obtain_dep ⟨B, R, G, O, g, ch⟩ := ch_extension_l W.model W.zfc s hs
  obtain_dep ⟨C, S, H, P, h, nch⟩ := not_ch_extension_l W.model W.zfc s hs
  obtain_dep ⟨U, u, wu⟩ := gm_extension_l W O g
  obtain_dep ⟨V, v, wv⟩ := gm_extension_l W P h
  exact_pack ⟨U, V, wu, wv, u ▸ ch, v ▸ nch⟩

theorem gm_countable_ground_l : ∃ W : Gm_world_m.{1}, WellFounded W.model.mem ∧
    ∃ s : Nat → W.model.Domain, Function.Surjective s := by
  obtain_dep ⟨M, z, wf, c⟩ := countable_ground_l
  exact ⟨⟨M, z⟩, wf, c⟩

open Model.SmallGraph in
/-- 小图宇宙是外部不可数的地模型；若有枚举，收集其全像就会产生一个属于自己的集合。 -/
theorem gm_uncountable_ground_l : ∃ W : Gm_world_m.{1}, WellFounded W.model.mem ∧
    ∀ e : Nat → W.model.Domain, ¬ Function.Surjective e := by
  refine ⟨⟨sg_structure.{0}, sg_project_zfc⟩, SG_set.mem_wf, ?_⟩
  intro e onto
  obtain ⟨a, all⟩ := SG_set.small_collect (show Nat → SG_set.{0} from e)
  obtain ⟨n, hn⟩ := onto a
  have irr (x : SG_set.{0}) : x ∉ x := by
    induction x using SG_set.mem_wf.induction with
    | h x ih => exact fun hx => ih x hx hx
  exact irr a ((all a).mpr ⟨n, hn.symm⟩)

end YesMetaZFC.SetTheory.Multiverse
