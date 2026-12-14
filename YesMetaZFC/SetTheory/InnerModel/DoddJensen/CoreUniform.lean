import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreOperations
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreAbsolute

/-! # 在 K 中统一选择有界公式的见证
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω X Y : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

theoremₛ Dj_core_d.uniform_l (cx : Dj_core_d k ω X) (cy : Dj_core_d k ω Y)
    {n} (φ : Delta0BinarySchema n) (ρ : Env M n) (par : ∀ i, Dj_core_d k ω (ρ.bound i))
    (total : ∀ i, M.mem i X → ∃ v, M.mem v Y ∧ φ.denote ρ v i) :
    ∃ f, Dj_core_d k ω f ∧ Fn0_d X Y f ∧ ∀ i v, Rd_entry_d i v f → φ.denote ρ v i := by
  let A : D.Domain := ⟨X,cx⟩
  let B : D.Domain := ⟨Y,cy⟩
  let η : Env D n := ⟨fun i => ⟨ρ.bound i,par i⟩,fun _ => A⟩
  let ψ : BinarySchema n := ⟨closedₛ[binary_pred_closed_l _ _ _ _ (fun _ => rfl) rfl rfl]
    binary_pred_m φ.toBinarySchema (fun i => .bound i.succ.succ) .newest (.bound 1)⟩
  have im := dj_core_inner_l Z ω
  have read (i v : D.Domain) : ψ.denote η i v ↔ φ.denote ρ v.val i.val := by
    have flip : ψ.denote η i v ↔ φ.denote η v i := by
      simp only [schema_read,ψ,binary_pred_sat_l]
      rfl
    apply flip.trans
    rw [BinarySchema.denote_iff,BinarySchema.denote_iff]
    exact (delta0_image_l e im.inj im.full φ.delta0 ((η.push v).push i)).trans
      (Formula.closed_env_l _ φ.code.closed (funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))))
  obtain_dep ⟨f,fn,pick⟩ := ZFC.uniformize_formula_l J (dj_core_zfc_l C hw) ψ η (X := A) (Y := B) (by
    intro i ia
    obtain_dep ⟨v,vy,sat⟩ := total i.val ia
    exact ⟨⟨v,cy.transitive_l Z vy⟩,vy,(read i _).mpr sat⟩)
  have outer := KP.kp_function_from_to_image_l l k e im.inj im.full fn
  refine ⟨f.val,f.property,fn0_of_function_l k outer,fun i v iv => ?_⟩
  obtain_dep ⟨w,_,iw⟩ := fn.2.2 ⟨i,cx.transitive_l Z (outer.input_mem_of_pairMember iv)⟩
    (outer.input_mem_of_pairMember iv)
  have eq : w.val = v := outer.1.2 i _ _ (KP.kp_edge_image_l l k e im.inj im.full iw) iv
  exact eq ▸ (read _ w).mp (pick _ _ iw)

end YesMetaZFC.SetTheory.InnerModel
