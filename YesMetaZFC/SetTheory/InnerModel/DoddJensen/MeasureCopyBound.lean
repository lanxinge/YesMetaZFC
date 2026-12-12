import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCopyEmbedding

/-! # 后继复制保持传递值域界

先在小层取代表函数的实际值域。它在大层的像落在给定的传递界中，因而大层
代表函数的全部取值都属于该界。常值超幂判据把这项包含关系送到下一阶段。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

theorem Dj_succ_copy_d.range_bounded_l (Z : M.Models ZF)
    {d Y B e P S Y' D X U c A R Δ X' U' j q i T T' : M.Domain}
    (h₀ : Dj_stage_d d Y B) (h : Dj_stage_d D X U)
    (sy : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) Y B e P S)
    (sx : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) X U c A R)
    (g : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) e S c R j sy.2.1 sx.2.1) (dd : Rd_entry_d d D j)
    (copy : Dj_succ_copy_d d Y B Y' D X U X' j q) (next : Dj_succ_d D X U Δ X' U' i)
    (tr : M.TransitiveSet T) (bound : ∀ x y, Rd_entry_d x y j → M.mem y T) (tt : Rd_entry_d T T' i) :
    ∀ x y, Rd_entry_d x y q → M.mem y T' := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨a,oa,hY⟩ := h₀.level
  obtain_dep ⟨b,ob,hX⟩ := h.level
  have ty := ja_value_trans_l K hY
  have tx := ja_value_trans_l K hX
  obtain_dep ⟨p₀,F₀,p,F,src,dst,_,read⟩ := copy
  obtain_dep ⟨r₀,c₀,G₀,C₀,V₀,raw₀,_⟩ := src
  obtain_dep ⟨r,c₁,G,C,V,raw,iso⟩ := dst
  obtain_dep ⟨r',G',c',p',C',V',F',raw',iso',_,_,_,const⟩ := next
  obtain ⟨_,_,_,rfl,rfl,rfl⟩ := raw.unique_l k raw'
  obtain rfl := iso.graph_unique_l Z iso'
  have m₀ := ((rp_model0_iff_l k).mp raw₀.2.2.2).map
  have m := (rp_model0_iff_l k).mp raw'.2.2.2
  have mark := ((const T T').mp tt).2
  intro x y xy
  obtain_dep ⟨f,f',⟨E,fE,_⟩,ff,rep⟩ := (read x y).mp xy
  have fY := g.inject.1.input_mem_of_pairMember ff
  obtain_dep ⟨L,lY,ran⟩ := (ja_value_closed_l K oa hY).1.exists_l k .range fY fY fY
  obtain_dep ⟨L',_,ll⟩ := g.inject.1.2.2 L lY
  have srcFn := (m₀.functions f (m₀.projection.input_mem_of_pairMember fE)).retarget_l (C := L)
    fun u v uv => (ran v).mpr ⟨u,uv⟩
  let ρ (d L f : M.Domain) : Env M 3 := ⟨fun n => [d,L,f].get n,fun _ => f⟩
  let φ := fn0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  have sat d L f : Formula.satisfies (ρ d L f) φ ↔ Fn0_d d L f := fn0_sat_l k.1 ..
  have dstFn := (sat D L' f').mp ((g.base_l I k sy.2 sx.2 ty tx (p := φ) (fn0_delta_l ..)
    (fn0_m_freeClosed _ _ _ rfl rfl rfl) (ρ d L f) (ρ D L' f')
    (Fin.cases dd (Fin.cases ll (Fin.cases ff (fun n => n.elim0))))).mp ((sat d L f).mpr srcFn))
  apply (dj_real_mem_const_l Z ob hX h.index h.ultra raw'.2.2.1 m raw'.2.1 iso' rep mark).mpr
  refine ⟨D,h.ultra.base.top,fun u hu => ?_⟩
  obtain_dep ⟨v,vl,uv⟩ := dstFn.2.1 u hu
  exact ⟨v,tr L' (bound L L' ll) v vl,uv⟩

end YesMetaZFC.SetTheory.InnerModel
