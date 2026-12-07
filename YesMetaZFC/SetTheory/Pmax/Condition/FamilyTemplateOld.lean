import YesMetaZFC.SetTheory.Pmax.Condition.FamilyTemplateExists
import YesMetaZFC.Model.SetTheory.Images.RealSequenceImage

/-! # 地面实参数的原规范载荷与截面秩 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (CM : M.Models ZFC) (ZE : E.Models ZF)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)

/-- 同一份列图的字面像恰好枚举原参数的像。 -/
private theorem kq_sequence_image_l (e : M.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {n : Nat} {s : M.Domain} {v : Fin n → M.Domain} (ws : Wt_seq_d I v s) :
    Wt_seq_d J (e ∘ v) (e s) := by
  refine ⟨?_,fun i x => ⟨?_,?_⟩⟩
  · intro p ps
    obtain ⟨p₀,p₀s,rfl⟩ := (ef s p).mp ps
    obtain_dep ⟨i,x,tag⟩ := ws.pairs p₀ p₀s
    exact ⟨e i,e x,image_kpair_l e ef tag⟩
  · intro ix
    obtain_dep ⟨i₀,x₀,h,rfl,rfl⟩ := image_entry_pull_l K ZE.1 e ei ef ix
    obtain ⟨j,nj,rfl⟩ := (ws.entries i₀ x₀).mp h
    exact ⟨j,image_num_l e ei ef Z.1 ZE.1 nj,rfl⟩
  · rintro ⟨j,nj,rfl⟩
    obtain ⟨i₀,h⟩ := num_exists_l K j.val
    have eq := num_unique_l ZE.1 (image_num_l e ei ef Z.1 ZE.1 h) nj
    exact eq ▸ (image_entry_iff_l e ei ef (KP.exists_pair K) ZE.1 i₀ (v j) s).mp
      ((ws.entries i₀ (v j)).mpr ⟨j,h,rfl⟩)

/-- 对任意原模板，旧参数的投影值已经等于地面公式真值。
    正枝取字面像，截面无枝由地面序数秩排除新分支。 -/
theorem co_family_old_template_l (e : M.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {ω Ω Λ A T : M.Domain} {n : Nat} {φ : Rt_form_m n}
    (d : Co_family_budget_d CM ω Ω Λ A) (hw : M.IsOmega ω) (hw' : E.IsOmega (e ω))
    (tW : M.mem T d.W) (repr : Kq_template_d I ω A d.B d.Q d.F T φ)
    (v : Fin n → M.Domain) (vB : ∀ i, M.mem (v i) d.B) :
    Kq_value_d J (e ω) (e d.Q) (e d.F) (e T) (e ∘ v) ↔ Rt_truth_d A d.B φ v := by
  obtain_dep ⟨s,b,ws,_,pack,read⟩ := repr v vB
  obtain_dep ⟨a,na⟩ := num_exists_l K n
  have ws' := kq_sequence_image_l CM ZE e ei ef ws
  have pack' := pack.image_l Z ZE e ei ef d.baire (ws.function_l I K na vB)
  have move : Tp_projection_d J (e ω) (e ω) (e d.Q) (e d.F) (e T) (e b) ↔
      Tp_projection_d I ω ω d.Q d.F T b :=
    ⟨tp_projection_reflect_l Z ZE e ei ef hw hw' (ZFC.dc_l I CM hw) d.pair d.words (d.tree T tW)
      (fn0_function_l K pack.1.1),fun h => h.image_l Z ZE e ei ef d.pair⟩
  exact (kq_value_iff_l ZE ws' pack').symm.trans (move.trans read)

end YesMetaZFC.SetTheory.Pmax
