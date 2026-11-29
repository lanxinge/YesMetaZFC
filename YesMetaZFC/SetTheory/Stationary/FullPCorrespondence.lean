import YesMetaZFC.SetTheory.Stationary.FullPModel

/-! # 实际坍塌对应的背景有界真值

先在两个诱导秩模型间使用完整公式传输，再以两边传递性读回背景 Δ₀ 真值。
函数图条目、函数性与传递性均直接消费同一接口；序数性由 KP 的原有有界
序数判别式恢复，不把秩模型内的任意无界真值误作背景真值。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m V P R : M.Domain} {G : M.Domain → Prop}
  (hω : M.IsOmega ω) (above : M.mem ω m)
  (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m)
  (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m)
  (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) m V)
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)
local notation "N" => ft_structure_l (ZFC.models_zf_l hZFC) order generic
local notation "NZ" => ZFC.models_zf_l (ft_models_zfc_l hZFC hω rank (Ft_carrier_d.refines_l _ carrier) order generic)
variable {e : M.Domain → E.Domain} {A q C L U f : E.Domain}
  (quot : Fe_quotient_d (ZFC.models_zf_l hZFC) (G := G) e V A q C L) (iso : Wc_iso_d C L U f)
  {jV : (ft_structure_l (ZFC.models_zf_l hZFC) order generic).Domain}
  (image : Ft_image_d (ZFC.models_zf_l hZFC) order generic V jV)
  (transV : (ft_structure_l (ZFC.models_zf_l hZFC) order generic).TransitiveSet jV)
include hω above regular strong rank carrier order generic quot iso image transV

/-- 两边背景中的 Δ₀ 真值精确对应，参数属于秩片段由实际对应自动恢复。 -/
theorem fe_collapse_delta_l {n} (φ : Formula 1 n) (closed : φ.FreeClosed) (delta : φ.IsDelta0)
    (ρ : Env (N) n) (η : Env E n)
    (related : ∀ i, Fe_collapse_d Z order generic e V q f (ρ.bound i) (η.bound i)) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  obtain ⟨w, hw⟩ := ft_image_total_l Z order generic ω
  have hwV := (ft_image_member_l Z order generic (fun _ hq => ft_generic_point_l Z carrier generic hq) hw image).mpr
    (ZF.v_ordinal_mem_l I Z rank above)
  obtain ⟨x, hx, _⟩ := fe_collapse_forward_l hZFC hω above regular strong rank carrier order generic quot iso image hwV
  let nV : Nonempty {p // (N).mem p jV} := ⟨⟨w, hwV⟩⟩
  let nU : Nonempty {x // E.mem x U} := ⟨⟨x, hx⟩⟩
  let ρ' : Env (rt_model_l (M := N) jV nV) n :=
    ⟨fun i => ⟨ρ.bound i, (related i).source_l Z order generic carrier image⟩, fun _ => ⟨w, hwV⟩⟩
  let η' : Env (rt_model_l (M := E) U nU) n :=
    ⟨fun i => ⟨η.bound i, (related i).target_l Z order generic iso⟩, fun _ => ⟨x, hx⟩⟩
  have move := fe_collapse_truth_l hZFC hω above regular strong rank carrier order generic quot iso
    image nV nU φ closed ρ' η' related
  have source := (rt_model_delta_l transV nV delta ρ').trans (Formula.closed_env_l φ closed (η := ρ) rfl)
  have target := (rt_model_delta_l iso.transitive nU delta η').trans (Formula.closed_env_l φ closed (η := η) rfl)
  exact source.symm.trans (move.trans target)

/-- 实际函数图的每个有序对条目在两边背景中双向保持。 -/
theorem Fe_collapse_d.entry_l (hE : Extensional E) {a b F : (N).Domain} {a' b' F' : E.Domain}
    (ha : Fe_collapse_d Z order generic e V q f a a')
    (hb : Fe_collapse_d Z order generic e V q f b b')
    (hF : Fe_collapse_d Z order generic e V q f F F') :
    Rd_entry_d a b F ↔ Rd_entry_d a' b' F' := by
  let ρ : Env (N) 3 := ⟨Fin.cases a (Fin.cases b (fun _ => F)), fun _ => a⟩
  let η : Env E 3 := ⟨Fin.cases a' (Fin.cases b' (fun _ => F')), fun _ => a'⟩
  exact (rd_entry0_sat_l NZ.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((fe_collapse_delta_l hZFC hω above regular strong rank carrier order generic quot iso image transV
      (rd_entry0_m (.bound 0) (.bound 1) (.bound 2)) (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl)
      (rd_entry0_delta_l ..) ρ η (Fin.cases ha (Fin.cases hb (fun _ => hF)))).trans (rd_entry0_sat_l hE η ..))

/-- 域、值域与函数图分别对应时，实际全域函数性在背景中双向保持。 -/
theorem Fe_collapse_d.function_l (hE : Extensional E) {B D F : (N).Domain} {B' D' F' : E.Domain}
    (hB : Fe_collapse_d Z order generic e V q f B B')
    (hD : Fe_collapse_d Z order generic e V q f D D')
    (hF : Fe_collapse_d Z order generic e V q f F F') : Fn0_d B D F ↔ Fn0_d B' D' F' := by
  let ρ : Env (N) 3 := ⟨Fin.cases B (Fin.cases D (fun _ => F)), fun _ => B⟩
  let η : Env E 3 := ⟨Fin.cases B' (Fin.cases D' (fun _ => F')), fun _ => B'⟩
  exact (fn0_sat_l NZ.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((fe_collapse_delta_l hZFC hω above regular strong rank carrier order generic quot iso image transV
      (fn0_m (.bound 0) (.bound 1) (.bound 2)) (fn0_m_freeClosed _ _ _ rfl rfl rfl)
      (fn0_delta_l ..) ρ η (Fin.cases hB (Fin.cases hD (fun _ => hF)))).trans (fn0_sat_l hE η ..))

/-- 对应对象的传递性是实际背景传递性。 -/
theorem Fe_collapse_d.transitive_l {p : (N).Domain} {x : E.Domain}
    (h : Fe_collapse_d Z order generic e V q f p x) : (N).TransitiveSet p ↔ E.TransitiveSet x := by
  let ρ : Env (N) 1 := ⟨fun _ => p, fun _ => p⟩
  let η : Env E 1 := ⟨fun _ => x, fun _ => x⟩
  exact (Formula.satisfies_isTransitive_iff ρ .newest).symm.trans
    ((fe_collapse_delta_l hZFC hω above regular strong rank carrier order generic quot iso image transV
      (Formula.isTransitive .newest) (by repeat constructor)
      (Formula.isTransitive_delta0 _) ρ η (fun _ => h)).trans (Formula.satisfies_isTransitive_iff η .newest))

/-- KP 的有界序数判别式把对应提升为两边背景的真实序数性。 -/
theorem Fe_collapse_d.ordinal_l (hE : E.Models KP) {p : (N).Domain} {x : E.Domain}
    (h : Fe_collapse_d Z order generic e V q f p x) : (N).IsOrdinal p ↔ E.IsOrdinal x := by
  let ρ : Env (N) 1 := ⟨fun _ => p, fun _ => p⟩
  let η : Env E 1 := ⟨fun _ => x, fun _ => x⟩
  exact (KP.ord0_sat_l (ZF.modelsKP NZ) ρ .newest).symm.trans
    ((fe_collapse_delta_l hZFC hω above regular strong rank carrier order generic quot iso image transV
      (KP.ord0_m .newest) (KP.ord0_m_freeClosed _ rfl) (KP.ord0_delta_l _) ρ η (fun _ => h)).trans
        (KP.ord0_sat_l hE η .newest))

end YesMetaZFC.SetTheory.Stationary
