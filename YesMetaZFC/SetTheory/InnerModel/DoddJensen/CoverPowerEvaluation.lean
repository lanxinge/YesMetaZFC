import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPowerCoherence

/-! # 临界点求值与相对超滤下的等价和隶属
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ δ B j U V P E F f g A H x y : M.Domain}
  {Φ : List Lr_formula} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open FilterZF
variable (hw : M.IsOmega ω) (h : Lr_map_d k ω B j Φ) (move : Rd_entry_d κ δ j) (kd : M.mem κ δ)
  (u : Ed_filter_d I j κ κ U) (pow : Dj_power_d k ω κ P) (ultra : Rel_ultra_d κ P V)
  (cut : Ra_cut_d U P V)
include hw h move kd u pow ultra cut

/-- 原像和 K 中的有界分离给出同一真值集，故在 κ 处读像即可。 -/
theoremₛ dj_large_iff_l (ck : Dj_core_d k ω κ)
    {n} (φ : Delta0UnarySchema n) (ρ η : Env M n)
    (par : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) j) (core : ∀ i, Dj_core_d k ω (ρ.bound i)) :
    (∃ X, M.mem X V ∧ ∀ i, M.mem i X → φ.toUnarySchema.denote ρ i) ↔ φ.toUnarySchema.denote η κ := by
  obtain_dep ⟨X, _, read, iff⟩ := h.derived_l Z hw move kd u φ ρ η par
  obtain_dep ⟨Y, cy, write⟩ := ck.sep_l Z hw φ ρ core
  obtain rfl := Z.1.eq_of_same_members X Y (fun i => (read i).trans (write i).symm)
  have xp := (pow X).mpr ⟨fun i ix => ((read i).mp ix).1, cy⟩
  constructor
  · rintro ⟨T, tv, all⟩
    have xv := ultra.upward T X tv xp fun i it => (read i).mpr ⟨ultra.base.bounds T tv i it, all i it⟩
    exact iff.mp (cut.1 X xv).2
  · exact fun q => ⟨X, cut.2 X xp (iff.mpr q), fun i ix => ((read i).mp ix).2⟩

variable (ck : Dj_core_d k ω κ) (ce : Dj_core_d k ω E) (ef : Rd_entry_d E F j)
  (cf : Dj_core_d k ω f) (cg : Dj_core_d k ω g)
  (fa : Rd_entry_d f A j) (gh : Rd_entry_d g H j) (ax : Rd_entry_d κ x A) (hy : Rd_entry_d κ y H)
  (af : Fn0_d δ F A) (hf : Fn0_d δ F H)
include ck ce ef cf cg fa gh ax hy af hf

theoremₛ dj_eval_eq_l : Rp_eq_d E V f g ↔ x = y := by
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 1) (.conj (rd_entry0_m (.bound 1) .newest (.bound 3))
      (rd_entry0_m (.bound 1) .newest (.bound 4)))
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) }
  let ρ (a b c : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)), fun _ => a⟩
  have sat a b c i : φ.toUnarySchema.denote (ρ a b c) i ↔
      ∃ z, M.mem z a ∧ Rd_entry_d i z b ∧ Rd_entry_d i z c := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1]
    rfl
  have iff := dj_large_iff_l Z hw h move kd u pow ultra cut ck φ (ρ E f g) (ρ F A H)
    (Fin.cases ef (Fin.cases fa (fun _ => gh))) (Fin.cases ce (Fin.cases cf (fun _ => cg)))
  refine Iff.trans ?_ (iff.trans ((sat F A H κ).trans ?_))
  · exact exists_congr fun T => and_congr_right fun _ => forall_congr' fun i =>
      imp_congr_right fun _ => (sat E f g i).symm
  · exact ⟨fun ⟨z, _, az, hz⟩ => ((fn0_function_l k af).1.2 κ x z ax az).trans
      ((fn0_function_l k hf).1.2 κ z y hz hy), fun eq => ⟨x, (af.bound_l ax).2, ax, eq.symm ▸ hy⟩⟩

theoremₛ dj_eval_mem_l : (∃ T, M.mem T V ∧ Dj_pointwise_d T E E f g) ↔ M.mem x y := by
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 2)
      (.conj (rd_entry0_m (.bound 2) (.bound 1) (.bound 4))
        (.conj (rd_entry0_m (.bound 2) .newest (.bound 5)) (.mem (.bound 1) .newest))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (.mem ..)))) }
  let ρ (a b c : M.Domain) : Env M 3 := ⟨Fin.cases a (Fin.cases b (fun _ => c)), fun _ => a⟩
  have sat a b c i : φ.toUnarySchema.denote (ρ a b c) i ↔
      ∃ r, M.mem r a ∧ ∃ s, M.mem s a ∧ Rd_entry_d i r b ∧ Rd_entry_d i s c ∧ M.mem r s := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1, Formula.satisfies_mem_iff]
    rfl
  have iff := dj_large_iff_l Z hw h move kd u pow ultra cut ck φ (ρ E f g) (ρ F A H)
    (Fin.cases ef (Fin.cases fa (fun _ => gh))) (Fin.cases ce (Fin.cases cf (fun _ => cg)))
  refine Iff.trans ?_ (iff.trans ((sat F A H κ).trans ?_))
  · exact exists_congr fun T => and_congr_right fun _ => forall_congr' fun i =>
      imp_congr_right fun _ => (sat E f g i).symm
  · exact ⟨fun ⟨r, _, s, _, ar, hs, rs⟩ =>
      (fn0_function_l k af).1.2 κ r x ar ax ▸ (fn0_function_l k hf).1.2 κ s y hs hy ▸ rs,
      fun xy => ⟨x, (af.bound_l ax).2, y, (hf.bound_l hy).2, ax, hy, xy⟩⟩

end YesMetaZFC.SetTheory.InnerModel
