import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestStock

/-! # 有限项族的逐点真值与选值

同一等级内即可判定固定有界公式的存在闭包，并在真点上给出见证项。
见证可以随输入走遍整层，无需一个共同的层内见证池。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A α X B L c R n G H : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : Ja_value_d B α X)
  (amen : Ra_closed_d A X) (well : M.IsSetCodedWellOrder I L X) (hs : Spred_d I c X A R)
  (g : Ra_grade_d k ω A X L n G H) {d : Nat} (f : Fin d → M.Domain) (fx : ∀ i, M.mem (f i) X)
include hw oa lev amen well hs g fx

theoremₛ Ra_grade_d.pick_l {φ : Formula 1 (d+1)} (hd : φ.IsDelta0) (cl : φ.FreeClosed) :
    ∃ p q, M.mem p X ∧ M.mem q X ∧ ∀ x, M.mem x X → ∀ ρ : Env M d,
      (∀ i, Ra_tm_d k X G (f i) x (ρ.bound i)) →
      (Ra_pos_d X H p x ↔ ∃ y, M.mem y X ∧ Formula.satisfies (ρ.push y) φ) ∧
      ((∃ y, M.mem y X ∧ Formula.satisfies (ρ.push y) φ) →
        ∃ y, Ra_tm_d k X G q x y ∧ Formula.satisfies (ρ.push y) φ) := by
  have tr := ja_value_trans_l K lev
  let N := smdl_structure_l I (R := R) hs.1.2.1
  obtain_dep ⟨p,q,px,qx,read⟩ := g.select_l Z hw oa lev amen well hs f fx
    (.bounded (.pure hd)) (pr_base_closed_l _ cl)
  refine ⟨p,q,px,qx,fun x xx ρ vals => ?_⟩
  let σ : Env N d := ⟨fun i => ⟨ρ.bound i,((vals i).mem_l tr).2.2⟩,fun _ => ⟨x,xx⟩⟩
  have sat (y : N.Domain) : Formula.satisfies (σ.push y) (pr_base_m φ) ↔
      Formula.satisfies (ρ.push y.val) φ := by
    refine (pr_base_sat_l I k hs tr (σ.push y) φ hd).trans (Formula.closed_env_l φ cl ?_)
    exact funext (Fin.cases rfl (fun _ => rfl))
  have ex : (∃ y, Formula.satisfies (σ.push y) (pr_base_m φ)) ↔
      ∃ y, M.mem y X ∧ Formula.satisfies (ρ.push y) φ :=
    ⟨fun ⟨y,h⟩ => ⟨y.val,y.property,(sat y).mp h⟩,fun ⟨y,yx,h⟩ => ⟨⟨y,yx⟩,(sat ⟨y,yx⟩).mpr h⟩⟩
  obtain ⟨hit,out⟩ := read x xx σ vals
  refine ⟨hit.trans ex,fun h => ?_⟩
  obtain_dep ⟨y,val,good⟩ := out (ex.mpr h)
  exact ⟨y.val,val,(sat y).mp good⟩

theoremₛ Ra_grade_d.truth_l {φ : Formula 1 d} (hd : φ.IsDelta0) (cl : φ.FreeClosed) :
    ∃ p, M.mem p X ∧ ∀ x, M.mem x X → ∀ ρ : Env M d,
      (∀ i, Ra_tm_d k X G (f i) x (ρ.bound i)) → (Ra_pos_d X H p x ↔ Formula.satisfies ρ φ) := by
  let v : Fin d → Term (d+1) := fun i => .bound i.succ
  have closed := (Definitional.Formula.freeClosed_bind_iff_of_closed v (fun _ => rfl) φ).mpr cl
  obtain_dep ⟨p,_,px,_,read⟩ := g.pick_l Z hw oa lev amen well hs f fx (hd.bind_l v) closed
  refine ⟨p,px,fun x xx ρ vals => (read x xx ρ vals).1.trans ?_⟩
  have sat y : Formula.satisfies (ρ.push y) (φ.bind v) ↔ Formula.satisfies ρ φ :=
    (Formula.satisfies_bind (ρ.push y) v φ).trans (Formula.closed_env_l φ cl rfl)
  exact ⟨fun ⟨y,_,h⟩ => (sat y).mp h,fun h => ⟨x,xx,(sat x).mpr h⟩⟩

end YesMetaZFC.SetTheory.InnerModel
