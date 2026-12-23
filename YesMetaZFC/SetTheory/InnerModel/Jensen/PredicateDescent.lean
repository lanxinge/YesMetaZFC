import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateWellFoundedImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice
import YesMetaZFC.SetTheory.KP.Iteration
import YesMetaZFC.Model.SetTheory.Source.OmegaClosed
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence

/-! # 有界初等图的下降列回收
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y R S j d f g i x y a r A z h D F u v w α : M.Domain}
variable {E B N ρ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 目标里没有极小元的子关系迫使源模型也看到非良基。
在源层按其规范良序逐点选前驱，KP 的自然数迭代给出真正属于源层的下降列。 -/
theoremₛ Ra_delta_map_d.descent_l (hw : M.IsOmega ω) (wx : M.mem ω X)
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ne : Nonempty {x // M.mem x X}) (l : (rt_model_l X ne).Models KP)
    (sep : Sep_schema_d (rt_model_l X ne))
    (map : Ra_delta_map_d k X Y j) (de : Rd_entry_d D E j) (rs : Rd_entry_d R S j)
    (bad : ¬ Wf_rel_d E S) : ∃ g, M.mem g X ∧ Fn0_d ω D g ∧ Wf_desc_d R g := by
  let N := rt_model_l X ne
  have tr := ja_value_trans_l K lx
  let d : N.Domain := ⟨D,map.inject.1.input_mem_of_pairMember de⟩
  let r : N.Domain := ⟨R,map.inject.1.input_mem_of_pairMember rs⟩
  have ill : ¬ Wf_rel_d d r := fun h => bad (map.inner_wf_l Z tr ne l sep de rs h)
  obtain ⟨B,miss⟩ := Classical.not_forall.mp ill
  obtain ⟨sub,miss⟩ := Classical.not_imp.mp miss
  obtain ⟨⟨a,ab⟩,no⟩ := Classical.not_imp.mp miss
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ set! (x y R) ⟪⌜rd_entry0_m⌝ₚ(y,x,R)⟫
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ := envₛ[R]
  have read x y : φ.toBinarySchema.denote ρ y x ↔ Rd_entry_d y x R := readₛ rd_entry0_sat_l Z.1 ..
  haveₛ⟨F,fx,fn,pick⟩ := ja_uniform_l Z oa lx B.property B.property φ ρ (by rowₛ [r.property]) (by
    intro x xb
    let u : N.Domain := ⟨x,tr _ B.property _ xb⟩
    apply Classical.byContradiction
    intro none
    exact no ⟨u,xb,fun v vb vu => none ⟨v.val,vb,(read _ _).mpr ((rt_entry_l tr ne Z.1 v u r).mp vu)⟩⟩)
  let f : N.Domain := ⟨F,fx⟩
  let w : N.Domain := ⟨ω,wx⟩
  have aw := rt_omega_l tr ne Z.1 w hw
  haveₛ⟨z,zero,_⟩ := aw.1.1
  haveₛ⟨g,fg,_,step⟩ := kp_iterate_l l sep aw zero ab ((rt_fn_l tr ne Z.1 B B f).mpr fn)
  have chain : Sb_chain_d w d r g := by
    refine ⟨fg.mono_target_l sub,fun i j u v succ iu jv => ?_⟩
    have uv := (rt_entry_l tr ne Z.1 u v f).mp (step _ _ _ _ succ iu jv)
    exact (rt_entry_l tr ne Z.1 v u r).mpr ((read _ _).mp (pick _ _ uv))
  refine ⟨g.val,g.property,?_⟩
  change Sb_chain_d w.val d.val r.val g.val
  transferₛ from chain via tr using [sb_chain_delta_l] reading sb_chain_sat_l

end YesMetaZFC.SetTheory.InnerModel
