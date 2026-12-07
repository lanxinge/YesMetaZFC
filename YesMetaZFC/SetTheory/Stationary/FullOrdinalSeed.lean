import YesMetaZFC.SetTheory.Stationary.FullOrdinalSeedSyntax
import YesMetaZFC.SetTheory.Stationary.FullSeedCollapse

/-! # 全塔中的统一低序数副本

地面 z↦ot(z∩β) 的实际图经 Łoś 给出种子的序型。不同支撑上的构造由规范
坍塌唯一识别；限制同构到前驱集给出全部前驱及跨序数成员关系，未假设商良基。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω δ V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω)
  (hV : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ V)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
local_alias "N" => ft_structure_l Z order generic
local_alias "NZ" => ZFC.models_zf_l (ft_models_zfc_l hZFC hω hV (Ft_carrier_d.refines_l _ carrier) order generic)

noncomputable def Ft_ordinal_d (β : M.Domain) (q : (N).Domain) : Prop := M.IsOrdinal β ∧
  ∃ s : Ft_rep_m I G, Ft_seed_d I β s ∧ Fo_type_d (M := N) (ft_class_l Z order generic s) q

include hω hV carrier order generic

/-- 已有支撑内的真实序型代表，逐点值是地面交迹的实际序型。 -/
theorem ft_ordinal_rep_l {A Y β : M.Domain} (hA : G A) (hY : M.IsUnionOf Y A)
    (hβ : M.IsOrdinal β) (sub : M.MemberSubset β Y) : ∃ t : Ft_rep_m I G,
    t.condition = A ∧
    (∀ z α, M.PairMember I z α t.graph ↔ M.mem z A ∧ Fo_trace_d β z α) ∧
    Ft_ordinal_d hZFC order generic β (ft_class_l Z order generic t) := by
  obtain_dep ⟨_, f, _, fn, graph⟩ := fo_trace_function_l Z hβ A
  let t : Ft_rep_m I G := ⟨A, Y, hY, f, fn.1, fn.2.1, hA⟩
  obtain_dep ⟨s, hs, _, seed⟩ := ft_seed_rep_l I Z hA hY sub
  have belowS : Ft_le_d (M := M) A s.condition := by rw [hs]; exact ft_le_refl_l hY
  let r : Fin 2 → Ft_rep_m I G := Fin.cases s (fun _ => t)
  let η : Env (N) 2 := ⟨fun i => ft_class_l Z order generic (r i), fun _ => ft_class_l Z order generic t⟩
  let φ : Formula 1 2 := fo_type_m (.bound 0) (.bound 1)
  have hφ : φ.FreeClosed := by simp -implicitDefEqProofs [φ]
  have holds : Ft_holds_d Z (source_core_l φ) r β := by
    refine ⟨A, hA, Fin.cases belowS (fun _ => ft_le_refl_l hY), fun z hz => ?_⟩
    obtain_dep ⟨α, _, hza⟩ := fn.2.2 z hz
    obtain_dep ⟨X, cap, type⟩ := ((graph z α).mp hza).2
    let w : Fin 2 → M.Domain := Fin.cases X (fun _ => α)
    refine ⟨w, Fin.cases ((seed.eval_l I Z.1 belowS hz X).mpr cap)
      (fun _ => (t.eval_at_l I Z.1 hz).mpr hza), ?_⟩
    exact (source_core_sat_l φ (⟨w, fun _ => β⟩ : Env M 2)).mpr
      ((fo_type_sat_l Z.1 _ _ _).mpr type)
  have native := (source_core_sat_l φ η).mp
    ((ft_los_l hZFC hω hV (Ft_carrier_d.refines_l _ carrier) order generic (source_core_l φ) (source_core_closed_l φ hφ)
      r η (fun _ => rfl) β).mpr holds)
  exact_pack ⟨t, rfl, graph, hβ, s, seed, (fo_type_sat_l NZ.1 η (.bound 0) (.bound 1)).mp native⟩

/-- 任意给定的真实序型图都表示同一低序数副本，规范表可直接调用。 -/
theorem ft_ordinal_trace_l {β : M.Domain} {t : Ft_rep_m I G} (hβ : M.IsOrdinal β)
    (sub : M.MemberSubset β t.support)
    (graph : ∀ z α, M.PairMember I z α t.graph ↔ M.mem z t.condition ∧ Fo_trace_d β z α) :
    Ft_ordinal_d hZFC order generic β (ft_class_l Z order generic t) := by
  obtain_dep ⟨u, hu, read, copy⟩ := ft_ordinal_rep_l hZFC hω hV carrier order generic t.generic t.union hβ sub
  have below : Ft_le_d (M := M) t.condition u.condition := by rw [hu]; exact ft_le_refl_l t.union
  have eq : Ft_eq_d I t u := by
    refine ⟨t.condition, t.generic, ft_le_refl_l t.union, below, fun z hz => ?_⟩
    have hz' : M.mem z u.condition := hu.symm ▸ hz
    obtain ⟨α, edge⟩ := (t.domain z).mp hz
    obtain ⟨γ, edge'⟩ := (u.domain z).mp hz'
    exact ⟨α, γ, (t.eval_at_l I Z.1 hz).mpr edge, (u.eval_at_l I Z.1 hz').mpr edge',
      ((graph z α).mp edge).2.unique_l Z ((read z γ).mp edge').2⟩
  exact ((ft_class_eq_l Z order generic t u).mpr eq).symm ▸ copy

/-- 每个严格低于塔高的序数都有实际副本。 -/
theorem ft_ordinal_total_l (hδ : M.IsLimitOrdinal δ) {β : M.Domain} (hβ : M.mem β δ) :
    ∃ q : (N).Domain, Ft_ordinal_d hZFC order generic β q := by
  obtain_dep ⟨A, Y, hA, hY, sub⟩ := ft_generic_support_l hZFC hω hδ hV carrier order generic
    (ZF.v_ordinal_mem_l I Z hV hβ)
  obtain_dep ⟨t, _, _, copy⟩ := ft_ordinal_rep_l hZFC hω hV carrier order generic hA hY (hδ.1.mem hβ) sub
  exact ⟨ft_class_l Z order generic t, copy⟩

/-- 同一地面序数的所有支撑与所有实际坍塌给出同一个商对象。 -/
theorem ft_ordinal_unique_l {β : M.Domain} {q r : (N).Domain}
    (h : Ft_ordinal_d hZFC order generic β q) (k : Ft_ordinal_d hZFC order generic β r) : q = r := by
  obtain_dep ⟨_, s, seedS, typeS⟩ := h
  obtain_dep ⟨_, t, seedT, typeT⟩ := k
  have eq : ft_class_l Z order generic s = ft_class_l Z order generic t := NZ.1.eq_of_same_members _ _
    (fun p => (ft_seed_exact_l hZFC hω hV carrier order generic seedS p).trans
      (ft_seed_exact_l hZFC hω hV carrier order generic seedT p).symm)
  exact (eq ▸ typeS).unique_l NZ typeT

/-- 种子坍塌图在 J(α) 处的实际值，就是 α 的规范副本。 -/
theorem ft_ordinal_value_l {α β : M.Domain} {s : Ft_rep_m I G} {q F p r : (N).Domain}
    (hβ : M.IsOrdinal β) (seed : Ft_seed_d I β s) (ordinal : (N).IsOrdinal q)
    (iso : Mc_iso_d (M := N) (ft_class_l Z order generic s) q F)
    (hα : M.mem α β) (image : Ft_image_d Z order generic α p) (edge : Rd_entry_d (M := N) p r F) :
    Ft_ordinal_d hZFC order generic α r := by
  obtain_dep ⟨t, _, _, seedT⟩ := ft_seed_rep_l I Z s.generic s.union
    (fun x hx => seed.1 x (hβ.transitive α hα x hx))
  have cut (v : (N).Domain) : (N).mem v (ft_class_l Z order generic t) ↔
      (N).mem v (ft_class_l Z order generic s) ∧ (N).mem v p := by
    constructor
    · intro hv
      obtain_dep ⟨γ, hγ, jγ⟩ := (ft_seed_exact_l hZFC hω hV carrier order generic seedT v).mp hv
      exact ⟨(ft_seed_exact_l hZFC hω hV carrier order generic seed v).mpr
        ⟨γ, hβ.transitive α hα γ hγ, jγ⟩, (ft_image_member_l Z order generic (fun _ hq => ft_generic_point_l Z carrier generic hq) jγ image).mpr hγ⟩
    · rintro ⟨hv, vp⟩
      obtain_dep ⟨γ, _, jγ⟩ := (ft_seed_exact_l hZFC hω hV carrier order generic seed v).mp hv
      exact (ft_seed_exact_l hZFC hω hV carrier order generic seedT v).mpr
        ⟨γ, (ft_image_member_l Z order generic (fun _ hq => ft_generic_point_l Z carrier generic hq) jγ image).mp vp, jγ⟩
  obtain_dep ⟨f, hf⟩ := fo_iso_predecessors_l NZ iso ordinal.transitive edge cut
  exact_pack ⟨hβ.mem hα, t, seedT, ordinal.mem (iso.function.bound_l edge).2, f, hf⟩

/-- 副本的全部前驱恰为严格较小地面序数的副本，没有额外前驱。 -/
theorem ft_ordinal_pred_l {β : M.Domain} {q : (N).Domain}
    (copy : Ft_ordinal_d hZFC order generic β q) (r : (N).Domain) :
    (N).mem r q ↔ ∃ α, M.mem α β ∧ Ft_ordinal_d hZFC order generic α r := by
  obtain_dep ⟨hβ, s, seed, ordinal, F, iso⟩ := copy
  constructor
  · intro hr
    obtain_dep ⟨p, edge⟩ := iso.onto r hr
    obtain_dep ⟨α, hα, image⟩ := (ft_seed_exact_l hZFC hω hV carrier order generic seed p).mp
      (iso.function.bound_l edge).1
    exact ⟨α, hα, ft_ordinal_value_l hZFC hω hV carrier order generic hβ seed ordinal iso hα image edge⟩
  · rintro ⟨α, hα, copyα⟩
    obtain_dep ⟨p, image⟩ := ft_image_total_l Z order generic α
    have hp := (ft_seed_exact_l hZFC hω hV carrier order generic seed p).mpr ⟨α, hα, image⟩
    obtain_dep ⟨v, hv, edge⟩ := iso.function.2.1 p hp
    have copyV := ft_ordinal_value_l hZFC hω hV carrier order generic hβ seed ordinal iso hα image edge
    exact ft_ordinal_unique_l hZFC hω hV carrier order generic copyV copyα ▸ hv

/-- 不同地面序数不能具有同一个副本；这里只用商模型的内部基础公理。 -/
theorem ft_ordinal_injective_l {α β : M.Domain} {q : (N).Domain}
    (ha : Ft_ordinal_d hZFC order generic α q) (hb : Ft_ordinal_d hZFC order generic β q) : α = β := by
  rcases Structure.IsOrdinal.trichotomy Z.1 ha.1 hb.1
      (KP.difference_exists_d (ZF.modelsKP Z)) (KP.intersection_exists_d (ZF.modelsKP Z) α β) with eq | lt | gt
  · exact Z.1.eq_of_same_members α β eq
  · exact (KP.mem_irrefl_d (ZF.modelsKP NZ) q
      ((ft_ordinal_pred_l hZFC hω hV carrier order generic hb q).mpr ⟨α, lt, ha⟩)).elim
  · exact (KP.mem_irrefl_d (ZF.modelsKP NZ) q
      ((ft_ordinal_pred_l hZFC hω hV carrier order generic ha q).mpr ⟨β, gt, hb⟩)).elim

theorem ft_ordinal_member_l {α β : M.Domain} {p q : (N).Domain}
    (ha : Ft_ordinal_d hZFC order generic α p) (hb : Ft_ordinal_d hZFC order generic β q) :
    (N).mem p q ↔ M.mem α β := by
  constructor
  · intro hpq
    obtain_dep ⟨γ, hγ, hc⟩ := (ft_ordinal_pred_l hZFC hω hV carrier order generic hb p).mp hpq
    exact (ft_ordinal_injective_l hZFC hω hV carrier order generic hc ha) ▸ hγ
  · exact fun h => (ft_ordinal_pred_l hZFC hω hV carrier order generic hb p).mpr ⟨α, h, ha⟩

end YesMetaZFC.SetTheory.Stationary
