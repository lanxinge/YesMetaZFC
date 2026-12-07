import YesMetaZFC.SetTheory.Pmax.Closure.ArchiveTransport
import YesMetaZFC.SetTheory.Pmax.Closure.NativeCommonModel

/-! # 从晚行的实际见证收集条件内的原档案列 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {W : Structure.{v}}

variable (K : M.Models KP) in
private set_predicate Cl_arch_pick_d / cl_arch_pick_m (ω z δ a E N J V i s) in M using K,K.1 :=
  ⟪s ∈ V ∧ ∃ p, ∃ v : 19, rd_entry0_sat_l(i,p,E) ∧ rt_tuple_sat_l(v,s) ∧
    Cl_limit_record_d(ω,z,δ,a,p,v) ∧ rd_entry0_sat_l(i,v[12] ,N) ∧ rd_entry0_sat_l(i,v[15] ,J)⟫

/-- 每个较晚行都包含相应早行的合法档案。用这些实际见证收集原档案列。 -/
theorem cl_archives_native_l (CM : M.Models ZFC) (k : W.Models KP)
    (e : W.Domain → M.Domain) (ei : Function.Injective e)
    (full : ∀ a x, M.mem x (e a) ↔ ∃ b, W.mem b a ∧ e b = x)
    {ω z δ a E N J V : W.Domain} {Ω F : M.Domain}
    (uniform : Sc_uniform_schema_d W ω) (nFn : Fn0_d ω V N) (jFn : Fn0_d ω V J)
    (ef : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (e E))
    (hw : M.IsOmega (e ω))
    (h : Cl_row_core_d CM (e ω) Ω (e z) (e δ) (e a) (e E) F (e N) (e J) (e V)) :
    ∃ F' : W.Domain, Fn0_d ω V F' ∧
      Cl_row_core_d CM (e ω) Ω (e z) (e δ) (e a) (e E) (e F') (e N) (e J) (e V) := by
  let K := ZF.modelsKP (ZFC.models_zf_l CM)
  have m {a b : W.Domain} := image_member_l e ei full (a := a) (b := b)
  have rd i s f := image_entry_iff_l e ei full (KP.exists_pair k) K.1 i s f
  let φ : BinarySchema 8 := {
    code := closedₛ cl_arch_pick_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 1) .newest }
  let ρ : Env W 8 := ⟨fun i => [ω,z,δ,a,E,N,J,V].get i,fun _ => V⟩
  have sat i s : φ.denote ρ i s ↔ Cl_arch_pick_d ω z δ a E N J V i s := readₛ cl_arch_pick_sat_l k ..
  obtain_dep ⟨F',_,fn,read⟩ := uniform φ ρ ω (fun _ h => h) (by
    intro i iw
    obtain_dep ⟨Y,_,iy⟩ := nFn.2.1 i iw
    obtain_dep ⟨L,_,il⟩ := jFn.2.1 i iw
    obtain_dep ⟨l,succ,lw⟩ := hw.1.2 (e i) (m.mpr iw)
    obtain_dep ⟨A,lA⟩ := (h.models.2 l).mp lw
    obtain_dep ⟨B,lB⟩ := (h.ideals.2 l).mp lw
    obtain_dep ⟨_,_,_,p,s,v,ip,_,sA,tag,check,vY,vL⟩ :=
      h.link succ.predecessor_mem ((rd i Y N).mp iy) ((rd i L J).mp il) lA lB
    obtain_dep ⟨s₀,sV,es⟩ := (full V s).mp ((h.union s).mpr ⟨l,lw,A,lA,sA⟩)
    subst s
    obtain_dep ⟨r,rpair,rE⟩ := ip
    obtain ⟨r₀,_,rfl⟩ := (full E r).mp rE
    obtain_dep ⟨_,⟨p₀,ep⟩⟩ := cl_pair_coordinates_l e full rpair
    subst p
    obtain ⟨v₀,ev⟩ := cl_tuple_coordinates_l e full tag
    have tip : Rd_entry_d (e i) (e p₀) (e E) := ⟨e r₀,rpair,rE⟩
    have tY : Rd_entry_d (e i) (e (v₀ 12)) (e N) := ((congrFun ev 12).trans vY).symm ▸ (rd i Y N).mp iy
    have tL : Rd_entry_d (e i) (e (v₀ 15)) (e J) := ((congrFun ev 15).trans vL).symm ▸ (rd i L J).mp il
    exact ⟨s₀,(sat i s₀).mpr ⟨sV,p₀,v₀,(rd i p₀ E).mpr tip,
      (cl_tuple_image_l K.1 k.1 e ei full).mpr (ev.symm ▸ tag),
      (cl_limit_record_image_l K k e ei full).mpr (ev.symm ▸ check),(rd i (v₀ 12) N).mpr tY,(rd i (v₀ 15) J).mpr tL⟩⟩)
  have fnV := fn.retarget_l (fun i s h => ((sat i s).mp (read i s h)).1)
  have ff := fn0_function_l k fnV
  have lift := image_function_l (hEN := K.1) (hPN := KP.exists_pair K) e ei full ff
  have cert i s (is : Rd_entry_d i s (e F')) : ∃ p, ∃ v : Fin 19 → M.Domain,
      Rd_entry_d i p (e E) ∧ Rt_tuple_d v s ∧ Cl_limit_record_d (e ω) (e z) (e δ) (e a) p v ∧
      Rd_entry_d i (v 12) (e N) ∧ Rd_entry_d i (v 15) (e J) := by
    obtain_dep ⟨j,t,jt,rfl,rfl⟩ := (image_entries_l e full ff.1.1 i s).mp is
    obtain_dep ⟨_,p,v,jp,tag,check,y,L⟩ := (sat j t).mp (read j t jt)
    exact_pack ⟨e p,fun i => e (v i),(rd j p E).mp jp,(cl_tuple_image_l K.1 k.1 e ei full).mp tag,
      (cl_limit_record_image_l K k e ei full).mp check,(rd j (v 12) N).mp y,(rd j (v 15) J).mp L⟩
  refine ⟨F',fnV,⟨⟨lift.1,lift.2.1⟩,h.models,h.ideals,?_,?_,h.theory,h.link,h.union,h.transitive⟩⟩
  · intro i s is
    obtain_dep ⟨p,v,ip,tag,check,_,_⟩ := cert i s is
    exact ⟨p,v,ip,tag,check⟩
  · intro i Y L iy il
    obtain_dep ⟨s,_,is⟩ := lift.2.2 i ((h.models.2 i).mpr ⟨Y,iy⟩)
    obtain_dep ⟨p,v,ip,tag,check,iy',il'⟩ := cert i s is
    obtain_dep ⟨q,P,_,_,iq,_,_,_,_,_⟩ := h.row i Y L iy il
    exact_pack ⟨p,(ef.2 i q p iq ip) ▸ P,s,v,ip,is,tag,check,h.models.1.2 i _ _ iy' iy,h.ideals.1.2 i _ _ il' il⟩

end YesMetaZFC.SetTheory.Pmax
