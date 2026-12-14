import YesMetaZFC.Model.SetTheory.LevyReflection.SmallImage
import YesMetaZFC.Model.SetTheory.Embedding.SubstructureImage

/-! # 内模型中反射层的外部初等坍塌

只把反射层上的相对化公式送到背景。这样，背景中新取的初等子结构
仍把内模型原有的真值送回自己的传递坍塌。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {N : Structure.{u}} (e : N.Domain → M.Domain)
  (ei : Function.Injective e) (ef : ∀ a y, M.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y)
  (W : N.Models ZF) (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "l" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
local_alias "J" => kp_pair_l l
variable {o V d S : N.Domain} {B j c R : M.Domain}
  (hw : M.IsOmega (e o)) (tv : N.TransitiveSet V)
  (src : Smem_d I c B R) (dst : Smem_d J d V S)
  (map : Smap_d I (e o) c (e d) B (e V) j)
include ei ef hw tv src dst map

theoremₛ Smap_d.inner_rel_l (ne : Nonempty {x // M.mem x B}) {n}
    (φ : Formula 1 n) (hc : φ.FreeClosed)
    (ρ : Env (rt_model_l B ne) n) (η : Env N n)
    (p : ∀ i, Rd_entry_d (ρ.bound i).val (e (η.bound i)) j) :
    Formula.satisfies ρ φ ↔ Formula.satisfies (η.push V)
      (lr_rel_m φ .newest (fun i => .bound i.succ)) := by
  have b := image_smem_l e ei ef l k dst
  let D := smdl_structure_l I (R := e S) b.1.2.1
  obtain_dep ⟨z,zv⟩ := b.1.2.1
  let σ : Env D n := ⟨fun i => ⟨e (η.bound i),map.1.1.output_mem_of_pairMember (p i)⟩,
    fun _ => ⟨z,zv⟩⟩
  have sat := (smem_formula_l I src ne φ ρ).trans
    (smap_source_l I Z hw src.1 b.1 map φ hc ⟨ρ.bound,ρ.free⟩ σ p)
  exact sat.trans ((lr_rel_decode_l I b.1 b.2 (image_transitive_l e ef tv) φ hc σ
    (image_env_l e (η.push V)) .newest (fun i => .bound i.succ) rfl (fun _ => rfl)).symm.trans
      (delta0_image_l e ei ef (lr_rel_delta_l ..) (η.push V)).symm)

theoremₛ Smap_d.inner_sat_l .. (ne φ hc) (ref : Lr_reflect_d φ V) (ρ η p) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ :=
  (map.inner_rel_l e ei ef W Z hw tv src dst ne φ hc ρ η p).trans
    (ref η (fun i => (image_member_l e ei ef).mp (map.1.1.output_mem_of_pairMember (p i)))).symm

/-- 与外部的小模型定理共用同一个逆坍塌接口。基础理论只需在目标的
实际隶属结构中成立，坍塌载体的成员归纳由背景 ZF 提供。 -/
theoremₛ Smap_d.inner_map_l (tr : M.TransitiveSet B) (wb : M.mem (e o) B)
    (mdl : (smdl_structure_l J (R := S) dst.1.2.1).Models KP) :
    Lr_map_d k (e o) B j [] := by
  let ne : Nonempty {x // M.mem x B} := ⟨⟨e o,wb⟩⟩
  refine ⟨tr,wb,rt_model_kpi_l Z tr ne ⟨rt_model_ext_l Z.1 tr ne,?_⟩,
    c,R,e d,e V,e S,image_transitive_l e ef tv,src,image_smem_l e ei ef l k dst,map,
    fun _ h => (List.not_mem_nil h).elim⟩
  intro s hs
  rw [Structure.satisfiesSentence_iff]
  intro f
  let τ : Env N 0 := ⟨Fin.elim0,fun _ => V⟩
  apply (map.inner_rel_l e ei ef W Z hw tv src dst ne s.formula s.freeClosed
    ⟨Fin.elim0,f⟩ τ (fun i => i.elim0)).mpr
  obtain_dep ⟨x,xv⟩ := dst.1.2.1
  exact (lr_rel_decode_l J dst.1 dst.2 tv s.formula s.freeClosed
    ⟨Fin.elim0,fun _ => ⟨x,xv⟩⟩ (τ.push V) .newest (fun i => .bound i.succ) rfl
    (fun i => i.elim0)).mpr ((Structure.satisfiesSentence_iff _ s).mp (mdl.2 s hs) _)

end YesMetaZFC.SetTheory.Internal
