import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderConstants

/-! # 常值嵌入的有界初等性
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X U δ Y V j A G T F : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Dj_base_d
variable (s : Dj_base_d k κ X U δ Y V j)
include s

theoremₛ mem_iff_l {a b x y} (ax : Rd_entry_d a x j) (by' : Rd_entry_d b y j) :
    M.mem a b ↔ M.mem x y := by
  obtain_dep ⟨_, _, _, _, sx, sy, g⟩ := s.graph
  exact g.mem_l k sx sy ax by'

theoremₛ edge_l {a b x y R S} (ax by')
    (rs : Rd_entry_d R S j) : Rd_entry_d a b R ↔ Rd_entry_d x y S := by
  obtain_dep ⟨_, _, _, _, sx, sy, g⟩ := s.graph
  obtain_dep ⟨_, _, lx⟩ := s.level
  exact g.entry_l k sx sy (ja_value_trans_l K lx) s.trans ax by' rs

end Dj_base_d

namespace Dj_extension_d
variable (s : Dj_extension_d k ω κ X U δ Y V j A G T F)
  {n : Nat} {φ ψ : Formula 1 n}
include s

variable {m : M.Domain} (main : Dj_principal_d κ δ A G T F m)
include main

theoremₛ const_at_l {f ξ x u} (xd : M.mem ξ δ) (fg : M.mem f G)
    (fx : Rs_const_d κ x f) (xu : Rd_entry_d x u m) : Dj_realize_d F f ξ u := by
  obtain_dep ⟨v, _, fv⟩ := s.value_l Z ⟨f, ξ, fg, xd⟩
  have eq := (s.constant_iff_l Z (show Dj_cval_d κ δ G F x v from ⟨f, fg, fx, ξ, xd, fv⟩)
    ((main.2 x u).mp xu).2).mpr rfl
  exact eq ▸ fv

theoremₛ principal_delta_l (choice : Dj_choice_d κ X G) (d : φ.IsDelta0) (c : φ.FreeClosed)
    (ρ η : Env M n) (par : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) m) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  have ex i : ∃ f, M.mem f G ∧ Rs_const_d κ (ρ.bound i) f :=
    ((main.2 _ _).mp (par i)).2.imp fun _ h => ⟨h.1, h.2.1⟩
  obtain_dep ⟨f, hf⟩ := Classical.axiomOfChoice ex
  obtain_dep ⟨x, xk⟩ := s.limit.2.1
  obtain_dep ⟨_, _, lx⟩ := s.level
  have fn := (s.inject_l Z).1
  obtain_dep ⟨ξ, _, xx⟩ := fn.2.2 x (ja_value_trans_l K lx κ (fn.input_mem_of_pairMember s.move) x xk)
  have xd := (s.mem_iff_l Z xx s.move).mp xk
  have hit := s.los_l Z choice d c ξ xd f (fun i => (hf i).1) η
    (fun i => s.const_at_l Z main xd (hf i).1 (hf i).2 (par i))
  obtain_dep ⟨u, uk, read⟩ := s.realize_l Z (s.principal_l Z xd) hit
  exact (Formula.closed_env_l φ c (ρ := ρ) (η := ⟨ρ.bound, fun _ => u⟩) rfl).trans (read ρ.bound (fun i => (hf i).2 u uk))

theoremₛ principal_inj_l : M.IsSetInjectionFromTo I m A T := by
  refine ⟨fn0_function_l k main.1, fun a b x ax bx => ?_⟩
  exact (s.constant_iff_l Z ((main.2 _ _).mp ax).2 ((main.2 _ _).mp bx).2).mp rfl

end Dj_extension_d

end YesMetaZFC.SetTheory.InnerModel
