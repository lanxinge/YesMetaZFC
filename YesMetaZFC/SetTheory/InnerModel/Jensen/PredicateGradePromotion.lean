import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeCumulative
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeGraph
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaTuple

/-! # 带参数高次公式沿内部次数上升
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R i A n t h D p v w α χ m v' E B G σ τ θ : M.Domain}
variable {K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl
variable {l : Nat} {Φ : (Fin l → M.Domain) → Prop}

omit cl in
/-- 将任意元数的高次关系限制到元组码，保留原来的一次理论查询。 -/
theoremₛ Rg_def_d.pack_l (sx : M.MemberSubset σ X) (px : M.mem p X)
    (test : Rg_def_d hs D σ Φ) :
    ∃ E, Rg_set_d k ω c X D σ E ∧ ∀ v, (∀ i, M.mem (v i) X) →
      ∀ t, M.mem t X → Rt_tuple_d (Fin.cases p v) t → (M.mem t E ↔ Φ v) := by
  have tr := ja_value_trans_l K lx
  haveₛ⟨χ,def',read⟩ := test
  let rel := fun t => ∃ w, Rg_input_d X D σ w ∧ ∃ v : Fin l → M.Domain,
    (∀ i, M.mem (v i) X) ∧ Rt_tuple_d (Fin.cases p v) t ∧ χ (Fin.cases w v)
  have ask : Rg_def_d hs D σ (n := 1) (fun v => rel (v 0)) :=
    ⟨_,def'.pack_l Z hs tr px,fun _ _ => Iff.rfl⟩
  haveₛ⟨E,graph,law⟩ := ask.set_l Z hw hs sx tr (ja_value_closed_l K oa lx).1 (Φ := rel)
  refine ⟨E,graph,fun v inside t tx tag => ((law t).trans (and_iff_right tx)).trans
    (Iff.trans ?_ (read _ inside).symm)⟩
  refine exists_congr fun w => and_congr_right fun _ => ⟨?_,fun h => ⟨v,inside,tag,h⟩⟩
  rintro ⟨v',_,other,hit⟩
  have eq : v' = v := funext fun i => congrFun (rt_tuple_inj_l other tag) i.succ
  exact eq ▸ hit

omit hw cl in
theoremₛ rg_unpack_l (px : M.mem p X) {Ψ : M.Domain → Prop}
    (ask : Rg_def_d hs D σ (n := 1) (fun v => Ψ (v 0)))
    (read : ∀ v, (∀ i, M.mem (v i) X) →
      ∀ t, M.mem t X → Rt_tuple_d (Fin.cases p v) t → (Ψ t ↔ Φ v)) :
    Rg_def_d hs D σ Φ := by
  have tr := ja_value_trans_l K lx
  have tuple := rs_tuple_l Z hs tr px (m := l)
  have test := tuple.guard_l (ask.reindex_l fun _ => (0 : Fin (l+1)))
  refine test.exists_l.congr_l fun v inside => ⟨fun ⟨t,tx,tag,hit⟩ =>
    (read _ inside _ tx tag).mp hit,fun hit => ?_⟩
  haveₛ⟨t,tx,tag⟩ := rt_tuple_closed_l k (ja_value_closed_l K oa lx).1 (Fin.cases p v) (Fin.cases px inside)
  exact ⟨t,tx,tag,(read v inside t tx tag).mpr hit⟩

/-- 模型内部任意有限跨度上的升阶，适用于带任意有限列实参的关系。 -/
theoremₛ Rg_def_d.raise_l (ot : M.IsOrdinal θ) (tx : M.MemberSubset θ X)
    (toLevel : Rth_level_d k ω c X θ m G τ)
    (high : Rth_above_d k ω c X θ ω m) (wt : M.mem ω τ)
    (below : Rth_level_d k ω c X θ n D σ) (nm : M.MemberSubset n m)
    (test : Rg_def_d hs D σ Φ) : Rg_def_d hs G τ Φ := by
  have sx : M.MemberSubset σ X := fun _ h => tx _ (below.unfold_l.2.1.sub_l ot _ h)
  have low : M.MemberSubset τ X := fun _ h => tx _ (toLevel.unfold_l.2.1.sub_l ot _ h)
  haveₛ⟨p,px⟩ := hs.1.2.1
  haveₛ⟨E,graph,read⟩ := test.pack_l Z hw oa lx hs sx px
  have lifted := graph.raise_l Z hw oa lx hs cl ot tx toLevel high wt below nm
  exact rg_unpack_l Z oa lx hs px (Ψ := fun t => M.mem t E)
    (lifted.form_l Z hw oa lx hs cl low) read

end YesMetaZFC.SetTheory.InnerModel
