import YesMetaZFC.Model.SetTheory.LevyReflection.Critical
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.DerivedPredicate

/-! # 逆坍塌图上派生测度的有界分离

小传递模型的原生 Δ₀ 分离给出所需真值集。随后用像中种子的满足关系，
直接判定原真值集是否为测度一。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

theorem rt_delta_sep_l {B : M.Domain} (tr : M.TransitiveSet B)
    (ne : Nonempty {x // M.mem x B}) (l : (rt_model_l B ne).Models KP)
    {n} (φ : Delta0UnarySchema n) (ρ : Env M n) (par : ∀ i, M.mem (ρ.bound i) B)
    {D : M.Domain} (db : M.mem D B) :
    ∃ A, M.mem A B ∧ ∀ x, M.mem x A ↔ M.mem x D ∧ φ.toUnarySchema.denote ρ x := by
  let N := rt_model_l B ne
  let d : N.Domain := ⟨D, db⟩
  let η : Env N n := ⟨fun i => ⟨ρ.bound i, par i⟩, fun _ => d⟩
  obtain_dep ⟨a, cut⟩ := KP.separation_exists_d l φ η d
  have read (x : N.Domain) : M.mem x.val a.val ↔ M.mem x.val D ∧ φ.toUnarySchema.denote ρ x.val := by
    refine (cut x).trans (and_congr_right fun _ => ?_)
    rw [UnarySchema.denote_iff, UnarySchema.denote_iff]
    exact (rt_model_delta_l tr ne φ.delta0 (η.push x)).trans
      (Formula.closed_env_l _ φ.code.closed (funext (Fin.cases rfl (fun _ => rfl))))
  exact ⟨a.val, a.property, fun x => ⟨fun h => (read ⟨x, tr a.val a.property x h⟩).mp h,
    fun h => (read ⟨x, tr D db x h.1⟩).mpr h⟩⟩

namespace Lr_map_d
variable (Z : M.Models ZF) {ω B j : M.Domain} {Φ : List Lr_formula}
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (h : Lr_map_d k ω B j Φ)
include h

theorem unmarked_l : ∃ z V, M.TransitiveSet V ∧ Spred_emb_d I ω B z V z j := by
  obtain_dep ⟨c, R, d, V, S, tv, src, dst, map, _⟩ := h.graph
  obtain_dep ⟨z, empty⟩ := KP.exists_empty k
  exact ⟨z, V, tv, c, R, d, S, src.empty_pred_l I empty, dst.empty_pred_l I empty, map⟩

theorem derived_l (hw : M.IsOmega ω) {D E a U : M.Domain}
    (de : Rd_entry_d D E j) (ae : M.mem a E) (u : Ed_filter_d I j a D U)
    {n} (φ : Delta0UnarySchema n) (ρ η : Env M n) (par : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) j) :
    ∃ A, M.mem A B ∧ (∀ x, M.mem x A ↔ M.mem x D ∧ φ.toUnarySchema.denote ρ x) ∧
      (M.mem A U ↔ φ.toUnarySchema.denote η a) := by
  obtain_dep ⟨A, ab, cut⟩ := rt_delta_sep_l h.trans h.ne_l (KPi.models_iff_l.mp h.native).1
    φ ρ (fun i => h.src_l (par i)) (h.src_l de)
  obtain_dep ⟨_, _, tv, emb⟩ := h.unmarked_l Z
  exact ⟨A, ab, cut, ed_value_delta_l I Z hw emb h.trans tv de ae u φ ρ η par ab cut⟩

end Lr_map_d
end YesMetaZFC.SetTheory
