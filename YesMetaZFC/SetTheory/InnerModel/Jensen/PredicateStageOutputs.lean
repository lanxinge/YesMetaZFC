import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeChoice

/-! # 成功域上同次数的输出图
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j d i x y A n z t H F v w α m B T W : M.Domain}
variable {G K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl
variable {g : Ru_kind M} (support : Ru_ready_d k ω c X d g)
include support

/-- 在一张代表表成功的行上选择输出。第一列 G 只在成功域 T 上有值，
第二列 F 是原来的代表，其余各行不影响这次选择。 -/
theoremₛ Ru_ready_d.outputs_l (old : Rs_def_d hs (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
    (tx : M.mem T X) (tw : M.MemberSubset T W)
    (gg : Ru_graph_d k ω c X g G) (fg : Fn0_d T X G)
    (gf : Ru_graph_d k ω c X g F) (ff : Fn0_d W X F)
    {Ψ : M.Domain → M.Domain → M.Domain → Prop}
    (mat : Rs_def_d hs (n := 3) (fun v => Ψ (v 0) (v 1) (v 2)))
    (yes : ∀ i w, Rd_entry_d i w G → ∀ x, Rd_entry_d i x F → ∃ y, M.mem y X ∧ Ψ y w x) :
    ∃ H, Fn0_d T X H ∧ Ru_graph_d k ω c X g H ∧
      ∀ i y, Rd_entry_d i y H → ∀ w x, Rd_entry_d i w G → Rd_entry_d i x F → Ψ y w x := by
  haveₛ⟨Γ,defΓ,pick⟩ := Rs_def_d.select_l Z hw oa lx hs cl old (m := 2) mat
  let fs : Fin 2 → M.Domain := fun i => [G,F].get i
  have graphs : ∀ i, Ru_graph_d k ω c X g (fs i) := by rowₛ
  have single : ∀ i t, M.mem t T → ∀ y z, Rd_entry_d t y (fs i) → Rd_entry_d t z (fs i) → y = z := by
    intro i t _
    have s₀ := (fn0_function_l k fg).1.2 t
    have s₁ := (fn0_function_l k ff).1.2 t
    exact Fin.cases (motive := fun i => ∀ y z, Rd_entry_d t y (fs i) →
      Rd_entry_d t z (fs i) → y = z) s₀ (Fin.cases s₁ (fun j => Fin.elim0 j)) i
  haveₛ⟨H,fh,gh,ok⟩ := support.witness_l Z hw oa lx hs cl tx graphs single
    (Φ := fun v => Ψ (v 0) (v 1) (v 2)) (support.first_l Z hw oa lx hs defΓ) (by
      intro i it
      haveₛ⟨w,wx,iw⟩ := fg.2.1 i it
      haveₛ⟨x,xx,ix⟩ := ff.2.1 i (tw _ it)
      let v : Fin 2 → M.Domain := fun j => [w,x].get j
      exact ⟨v,by rowₛ,by rowₛ,pick v (by rowₛ) (yes _ _ iw _ ix)⟩)
  refine ⟨H,fh,gh,fun i y iy w x iw ix => ?_⟩
  exact ok _ _ iy (fun j => [w,x].get j) (by rowₛ)

end YesMetaZFC.SetTheory.InnerModel
