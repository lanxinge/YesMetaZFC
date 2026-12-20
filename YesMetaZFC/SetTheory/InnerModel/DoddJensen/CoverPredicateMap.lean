import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CorePredicateRegion
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpan
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverElementary

/-! # 有界关系谓词下的 Jensen 层映射

内部的层值计算经由初等图到达目标传递集，再用向上绝对性读入背景。
不需要在反射表中加入层值公式。两个谓词可以不同，因而也适用于早期壳。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ κ δ i R P j B X : M.Domain} {Φ : List Lr_formula}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
include hw

theoremₛ Dj_hull_map_d.fix_relation_l (h : Dj_hull_map_d k ω μ δ κ B j Φ) (id' : M.mem i δ) (rel : M.IsSetRelationOn I R i)
    (hi : ∃ x, Rd_entry_d x i j) (hr : ∃ y, Rd_entry_d y R j) :
    M.mem i κ ∧ Rd_entry_d R R j := by
  have m := h.toLr_map_d
  obtain_dep ⟨x,xi⟩ := hi
  have xk := (m.mem_l Z hw xi h.move).mpr id'
  have ik : M.mem i κ := m.unique_l (h.fixed x xk) xi ▸ xk
  obtain_dep ⟨y,yr⟩ := hr
  obtain_dep ⟨_,_,_,_,_,tr,src,dst,map,_⟩ := m.graph
  have eq := map.relation_preimage_l Z hw m.trans tr src dst (h.fixed i ik)
    (fun a ai => h.fixed a (h.limit.1.transitive i ik a ai)) yr rel
  exact ⟨ik,eq ▸ yr⟩

variable (rr : Rd_entry_d R P j) in
include rr in
theoremₛ lr_predicate_map_l {a b} (m : Lr_map_d k ω B j Φ) (ab : Rd_entry_d a b j) (level : Ja_value_d R a X) :
    ∃ Y, Rd_entry_d X Y j ∧ Ja_value_d P b Y := by
  let N := rt_model_l B m.ne_l
  let r : N.Domain := ⟨R,m.src_l rr⟩
  let u : N.Domain := ⟨a,m.src_l ab⟩
  obtain_dep ⟨L,lev⟩ := ja_value_exists_l m.native r u
  have raw : Ja_value_d R a L.val := Ja_value_d.image_l (M := N) (N := M) Subtype.val
    (fun _ _ h => Subtype.ext h) (rt_model_full_l m.trans m.ne_l) (A := r) (a := u) (Y := L) lev
  obtain rfl := ja_value_unique_l K level raw
  obtain_dep ⟨Y,ly⟩ := m.value_l L.property
  let ρ : Env N 3 := ⟨Fin.cases r (Fin.cases u (fun _ => L)),fun _ => r⟩
  obtain_dep ⟨_,_,_,V,_,tr,src,dst,map,_⟩ := m.graph
  let v : Nonempty {x // M.mem x V} := ⟨⟨P,map.1.1.output_mem_of_pairMember rr⟩⟩
  let T := rt_model_l V v
  let p : T.Domain := ⟨P,map.1.1.output_mem_of_pairMember rr⟩
  let t : T.Domain := ⟨b,map.1.1.output_mem_of_pairMember ab⟩
  let y : T.Domain := ⟨Y,map.1.1.output_mem_of_pairMember ly⟩
  let σ : Env T 3 := ⟨Fin.cases p (Fin.cases t (fun _ => y)),fun _ => p⟩
  let φ := ja_value_m (.newest : Term 3) (.bound 1) (.bound 2)
  have cf : φ.FreeClosed := by simp -implicitDefEqProofs [φ]
  have hp : ∀ i, Rd_entry_d (ρ.bound i).val (σ.bound i).val j :=
    Fin.cases rr (Fin.cases ab (fun _ => ly))
  have eq : Formula.satisfies ρ φ ↔ Formula.satisfies σ φ :=
    (smem_formula_l I src m.ne_l φ ρ).trans ((smap_source_l I Z hw src.1 dst.1 map φ
      cf ⟨ρ.bound,ρ.free⟩ ⟨σ.bound,σ.free⟩ hp).trans (smem_formula_l I dst v φ σ).symm)
  have out : Ja_value_d (M := T) p t y := (ja_value_sat_l σ .newest (.bound 1) (.bound 2)).mp
    (eq.mp ((ja_value_sat_l ρ .newest (.bound 1) (.bound 2)).mpr lev))
  exact ⟨Y,ly,Ja_value_d.image_l (M := T) (N := M) Subtype.val
    (fun _ _ h => Subtype.ext h) (rt_model_full_l tr v) (A := p) (a := t) (Y := y) out⟩

end YesMetaZFC.SetTheory.InnerModel
