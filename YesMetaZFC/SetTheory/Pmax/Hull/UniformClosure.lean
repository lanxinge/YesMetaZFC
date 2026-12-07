import YesMetaZFC.Model.SetTheory.Source.UniformSchema
import YesMetaZFC.SetTheory.Pmax.Hull.CofinalClosure
import YesMetaZFC.Model.SetTheory.LevyReflection.Decode

/-! # 遗传片段中临界长度的原语言统一化 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 小于片段共尾度的定义域允许实际选择一族见证。
    见证值域和选择图都落回同一个片段，参数可取任意片段元素。 -/
theorem mh_h_uniform_schema_l {ω θ ν K c S κ : M.Domain} (hw : M.IsOmega ω)
    (cf : M.IsCofinality I ν θ) (wθ : M.mem ω θ) (kθ : M.mem κ θ) (kν : M.mem κ ν)
    (layer : H_d I θ K) (src : Smem_d I c K S) :
    Sc_uniform_schema_d (smdl_structure_l I (R := S) src.1.2.1)
      ⟨κ,ZF.h_ordinal_l I Z (cf.hasCofinalSequence.elim fun _ h => h.isLimitOrdinal) layer kθ⟩ := by
  obtain_dep ⟨_,cc⟩ := cf.hasCofinalSequence
  let L := smdl_structure_l I (R := S) src.1.2.1
  let tr := ZF.h_transitive_l I Z layer
  let ext := smem_ext_l I src.1 src.2 tr Z.1
  intro n φ ρ A sub total
  let η := (image_env_l (M := L) (N := M) Subtype.val ρ).push K
  let j (k : Fin (n+2)) : Term (n+3) := .bound (Fin.cases 0 (Fin.cases 1 (fun k => k.succ.succ.succ)) k)
  let ψ : BinarySchema (n+1) := {
    code := closedₛ[lr_rel_closed_l _ φ.code.closed _ _ rfl (fun _ => rfl)] lr_rel_m φ.code.erase (.bound 2) j }
  have read (x y : L.Domain) : ψ.denote η x.val y.val ↔ φ.denote ρ x y := by
    apply (BinarySchema.read_open _ _ η x.val y.val).trans
    exact (lr_rel_decode_l I src.1 src.2 tr φ.code.erase φ.code.closed ((ρ.push x).push y)
      ((η.push x.val).push y.val) (.bound 2) j rfl
      (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))).trans (BinarySchema.denote_iff φ ρ x y).symm
  have small : M.MemberSubset A.val κ := fun x hx => by
    let y : L.Domain := ⟨x,tr A.val A.property x hx⟩
    exact (smem_member_l I src.1 src.2 y _).mp (sub y ((smem_member_l I src.1 src.2 y A).mpr hx))
  obtain_dep ⟨f,fn,readF⟩ := ZFC.uniformize_formula_l I CM ψ η (X := A.val) (Y := K) (by
    intro x hx
    let a : L.Domain := ⟨x,tr A.val A.property x hx⟩
    obtain_dep ⟨b,hb⟩ := total a ((smem_member_l I src.1 src.2 a A).mpr hx)
    exact ⟨b.val,b.property,(read a b).mpr hb⟩)
  have aκ := ZF.exists_inclusionInjection Z I small
  have fK := mh_cofinal_function_l CM hw cf wθ kθ kν layer A.property aκ fn
  obtain_dep ⟨B,ran⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  have fb : M.IsSetFunctionFromTo I f A.val B := ⟨fn.1,fn.2.1,fun x hx => by
    obtain_dep ⟨y,_,xy⟩ := fn.2.2 x hx
    exact ⟨y,(ran y).mpr ⟨x,xy⟩,xy⟩⟩
  have bκ := ZF.ordinal_image_bound_l I Z (cc.1.1.mem kθ) aκ fb
    (fun y hy => ((ran y).mp hy).imp fun x xy => ⟨fn.input_mem_of_pairMember xy,xy⟩)
  have bK := mh_cofinal_hmem_l CM hw cf wθ kθ kν layer
    (fun y hy => ((ran y).mp hy).elim fun x xy => fn.output_mem_of_pairMember xy) bκ
  let g : L.Domain := ⟨f,fK⟩
  let C : L.Domain := ⟨B,bK⟩
  refine ⟨g,C,(smem_fn0_l I Z.1 src tr A C g).mpr (fn0_of_function_l (ZF.modelsKP Z) fb),fun x y xy => ?_⟩
  let τ : Env L 3 := ⟨fun k => [x,y,g].get k,fun _ => g⟩
  let σ := image_env_l (M := L) (N := M) Subtype.val τ
  have xy₀ : Rd_entry_d x.val y.val f := (rd_entry0_sat_l Z.1 σ (.bound 0) (.bound 1) (.bound 2)).mp
    ((smem_delta_image_l I src tr (rd_entry0_delta_l ..) τ).mp ((rd_entry0_sat_l ext τ (.bound 0) (.bound 1) (.bound 2)).mpr xy))
  exact (read x y).mp (readF x.val y.val xy₀)

end YesMetaZFC.SetTheory.Pmax
