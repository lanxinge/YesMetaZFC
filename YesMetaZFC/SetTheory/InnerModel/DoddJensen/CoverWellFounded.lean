import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverFirstGap
import YesMetaZFC.SetTheory.Collapse.NumericReference

/-! # 目标 K 秩段中编号关系的真实良基性
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A : M.Domain} {Φ : List Lr_formula}
  (Z : M.Models ZF) (hw : M.IsOmega ω)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable (h : Dj_lift_d k ω μ δ κ τ η B j A Φ)

variable (e : Extensional M) in
private set_predicate Dj_well_d / dj_well_m (G X R) in M using e :=
  ⟪∀ T ∈ G, T ⊆ X → ∀ a ∈ T, ∃ y ∈ T, ∀ x ∈ T, ¬ rd_entry0_sat_l(x,y,R)⟫

private theoremₛ dj_well_delta_l {n} (G X R : Term n) : (dj_well_m G X R).IsDelta0 :=
  .forallMem _ (.imp (.atom ..) (.forallMem _ (.existsMem _ (.forallMem _ (.neg (rd_entry0_delta_l ..))))))

include hw h in
theoremₛ Dj_lift_d.well_l {S R T f G V : M.Domain} {a r : D.Domain}
    (ag : Rd_entry_d A G j) (rank : V_d I τ V) (read : ∀ x, M.mem x V → (M.mem x G ↔ Dj_core_d k ω x))
    (sa : Rd_entry_d S a.val j) (rr : Rd_entry_d R r.val j)
    (av : M.mem a.val V) (iso : Wc_iso_d S R T f) : Wf_rel_d a r ∧ Wc_ext_d a r := by
  let e : D.Domain → M.Domain := Subtype.val
  have im := dj_core_inner_l Z ω
  let φ : Formula 1 3 := .conj (dj_well_m (.bound 0) (.bound 1) (.bound 2)) (wc_ext_m (.bound 1) (.bound 2))
  let ρ (a b c : M.Domain) : Env M 3 := ⟨fun i => [a,b,c].get i, fun _ => a⟩
  have sat a b c : Formula.satisfies (ρ a b c) φ ↔ Dj_well_d a b c ∧ Wc_ext_d b c := by
    simp only [φ, Formula.satisfies_conj_iff, dj_well_sat_l Z.1, wc_ext_sat_l Z.1]; rfl
  have rel := h.toLr_map_d.delta_l Z hw φ ⟨dj_well_m_freeClosed _ _ _ rfl rfl rfl, wc_ext_m_freeClosed _ _ rfl rfl⟩
    (.conj (dj_well_delta_l ..) (wc_ext_delta_l ..)) (ρ A S R) (ρ G a.val r.val)
    (Fin.cases ag (Fin.cases sa (Fin.cases rr (fun i => i.elim0))))
  have first : Dj_well_d A S R := fun D _ sub x xd => iso.well_founded_l k D sub ⟨x, xd⟩
  obtain ⟨wf, ext⟩ := (sat G a.val r.val).mp (rel.mp ((sat A S R).mpr ⟨first, iso.extensional_l Z.1⟩))
  constructor
  · rintro B' sub ⟨x, xb⟩
    have bv := v_subset_mem_l I rank av (KP.kp_sub_image_l e im.full sub)
    obtain_dep ⟨y, yb, min⟩ := wf B'.val ((read B'.val bv).mpr B'.property)
      (KP.kp_sub_image_l e im.full sub) x.val xb
    exact ⟨⟨y, B'.property.transitive_l Z yb⟩, yb, fun z zb zy =>
      min z.val zb (KP.kp_edge_image_l l k e im.inj im.full zy)⟩
  · let ξ : Env D 2 := ⟨Fin.cases a (fun _ => r), fun _ => a⟩
    exact (wc_ext_sat_l W.1 ξ .newest (.bound 1)).mp
      ((delta0_image_l e im.inj im.full (wc_ext_delta_l ..) ξ).mpr
        ((wc_ext_sat_l Z.1 _ _ _).mpr ext))

end YesMetaZFC.SetTheory.InnerModel
