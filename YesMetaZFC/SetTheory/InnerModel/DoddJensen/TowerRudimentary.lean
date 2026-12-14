import YesMetaZFC.SetTheory.InnerModel.DoddJensen.TowerSeparation

/-! # 编码扩张中容纳整个 Jensen 有限基的值域
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ L U δ V j X Y H : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {D : M.Domain} (t : Dj_tower_d k ω κ L U δ V j X Y H) (cd : Dj_coded_d k ω L δ j H D)
include t cd

namespace Dj_coded_d

/-- 给定一个函数符号，同时加入所有成员已在原载体中的输出。 -/
theoremₛ rud_l (r : Rd_sym) :
    ∃ E, Dj_coded_d k ω L δ j H E ∧ M.MemberSubset D E ∧
      ∀ a b c x, M.mem a D → M.mem b D → M.mem c D → M.MemberSubset x D → Rd_fun_d r a b c x → M.mem x E := by
  let φ : Formula 1 4 := rd_member_m r (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  obtain_dep ⟨E, ce, sub, add⟩ := cd.form_l Z t (φ := φ) (rd_member_delta_l ..)
    (rd_member_closed_l _ _ _ _ _ rfl rfl rfl rfl) (Rd_mem_d r) (fun ρ => rd_member_sat_l k ρ r _ _ _ _)
  exact ⟨E, ce, sub, fun a b c x ha hb hc xd val =>
    add a b c x ha hb hc xd (fun u _ => val u)⟩

theoremₛ pairs_l : ∃ E, Dj_coded_d k ω L δ j H E ∧ Rd_pair_step_d D E := by
  obtain_dep ⟨E, ce, sub, add⟩ := cd.rud_l Z t .pair
  refine ⟨E, ce, sub, fun a b p ha hb pair => add a b a p ha hb ha ?_ pair⟩
  intro x xp
  exact ((pair x).mp xp).elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)

theoremₛ bound_l :
    ∃ E, Dj_coded_d k ω L δ j H E ∧ M.MemberSubset D E ∧
      ∀ r a b c x, M.mem a D → M.mem b D → M.mem c D → Rd_fun_d r a b c x → M.MemberSubset x E := by
  obtain_dep ⟨D₁, c₁, p₁⟩ := cd.pairs_l Z t
  obtain_dep ⟨D₂, c₂, p₂⟩ := c₁.pairs_l Z t
  obtain_dep ⟨D₃, c₃, p₃⟩ := c₂.pairs_l Z t
  obtain_dep ⟨D₄, c₄, p₄⟩ := c₃.pairs_l Z t
  obtain_dep ⟨E, ce, sub, add⟩ := c₄.rud_l Z t .fiber
  have old : M.MemberSubset D D₄ := fun x hx => p₄.1 x (p₃.1 x (p₂.1 x (p₁.1 x hx)))
  have tr := cd.1
  have fibres a b x (ha : M.mem a D) (hb : M.mem b D) (hx : Rd_fiber_d a b x) : M.mem x E :=
    add a b a x (old a ha) (old b hb) (old a ha)
      (fun y hy => old y (rd_entry_transitive_l tr ha ((hx y).mp hy)).1) hx
  have bound := rd_output_bound_l tr p₁ p₂ p₃ p₄ sub fibres
  exact ⟨E, ce, fun x hx => sub x (old x hx), fun r a b c x ha hb hc h y hy =>
    bound r a b c y ha hb hc ((h y).mp hy)⟩

/-- 归纳只遍历固定的十三个符号。各次加入针对原载体中的所有参数，
后续载体的增大不改变已得到的输出。 -/
theoremₛ values_l :
    ∃ E, Dj_coded_d k ω L δ j H E ∧ M.MemberSubset D E ∧ ∀ x, Rd_value_d D x → M.mem x E := by
  obtain_dep ⟨B, cb, db, bound⟩ := cd.bound_l Z t
  have go (s : List Rd_sym) : ∃ E, Dj_coded_d k ω L δ j H E ∧ M.MemberSubset B E ∧
      ∀ r, r ∈ s → ∀ a b c x, M.mem a D → M.mem b D → M.mem c D → Rd_fun_d r a b c x → M.mem x E := by
    induction s with
    | nil => exact ⟨B, cb, fun _ h => h, fun _ h => (List.not_mem_nil h).elim⟩
    | cons r s ih =>
      obtain_dep ⟨T, ct, bt, prev⟩ := ih
      obtain_dep ⟨E, ce, te, add⟩ := ct.rud_l Z t r
      have dt : M.MemberSubset D T := fun x xd => bt x (db x xd)
      refine ⟨E, ce, fun x xb => te x (bt x xb), ?_⟩
      intro q hq a b c x ha hb hc val
      rcases List.mem_cons.mp hq with rfl | hs
      · exact add a b c x (dt a ha) (dt b hb) (dt c hc)
          (fun y hy => bt y (bound _ a b c x ha hb hc val y hy)) val
      · exact te x (prev _ hs a b c x ha hb hc val)
  obtain_dep ⟨E, ce, be, all⟩ := go rd_menu_l
  refine ⟨E, ce, fun x xd => be x (db x xd), ?_⟩
  rintro x ⟨r, a, b, c, ha, hb, hc, val⟩
  exact all r (rd_menu_mem_l r) a b c x ha hb hc val

end Dj_coded_d

end YesMetaZFC.SetTheory.InnerModel
