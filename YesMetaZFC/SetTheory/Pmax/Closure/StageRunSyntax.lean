import YesMetaZFC.SetTheory.Pmax.Closure.StageRowSyntax
import YesMetaZFC.SetTheory.Pmax.Closure.StageRun

/-! # 同时前段的完整内部检验及可解读的阶段证书表 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

section Fields
variable (K : M.Models KP)
local_alias "I" => kp_pair_l K

/-- 阶段码精确读取公共高度与参数，档案恢复的载体也是原模型列在该阶段的载体。 -/
set_predicate Cl_stage_package_d / cl_stage_package_m (ω z E Qs H As t v:6) in M using K,K.1,I :=
  ⟪rd_entry0_sat_l(t,v[0] ,H) ∧ rd_entry0_sat_l(t,v[1] ,As) ∧
    Cl_countable_rows_native_d(ω,z,v[0] ,v[1] ,E,v[2] ,v[3] ,v[4] ,v[5] ) ∧
    ∀ i Q, rd_entry0_sat_l(i,Q,Qs) → ∃ c Y R,
      rd_entry0_sat_l(i,Y,v[3] ) ∧ rd_entry0_sat_l(t,c,Q) ∧ Smem_d(c,Y,R)⟫

set_predicate Cl_stage_package_entry_d / cl_stage_package_entry_m (ω z E Qs H As t r) in M using K,K.1 :=
  ⟪∃ v : 6, rt_tuple_sat_l(v,r) ∧ Cl_stage_package_d(ω,z,E,Qs,H,As,t,v)⟫

set_predicate Cl_stage_packages_d / cl_stage_packages_m (ω z E α Qs H As S) in M using K,K.1,I :=
  ⟪esp_function(S) ∧ esp_domain(α,S) ∧
    ∀ t r, rd_entry0_sat_l(t,r,S) → Cl_stage_package_entry_d(ω,z,E,Qs,H,As,t,r)⟫

end Fields

variable (K : M.Models KP)
local_alias "I" => kp_pair_l K

/-- 内部前段检查保存完整初等图、共同箭头及临界点以下的逐点恒等式。 -/
set_predicate Cl_stage_run_native_d / cl_stage_run_m (ω Ω z E α T Qs Gs H As L S) in M using K,K.1,I :=
  ⟪esp_function(Qs) ∧ esp_domain(ω,Qs) ∧ esp_function(Gs) ∧ esp_domain(ω,Gs) ∧
    esp_function(As) ∧ esp_domain(α,As) ∧
    (∀ i Q G, rd_entry0_sat_l(i,Q,Qs) → rd_entry0_sat_l(i,G,Gs) → it_diagram_kp_sat_l(ω,α,T,Q,G)) ∧
    Cl_stage_packages_d(ω,z,E,α,Qs,H,As,S) ∧
    (∀ i l Q G Q' G', rd_entry0_sat_l(i,Q,Qs) → rd_entry0_sat_l(i,G,Gs) → rd_entry0_sat_l(l,Q',Qs) →
      rd_entry0_sat_l(l,G',Gs) → ∀ t s f g, It_map_d(G,t,s,f) → It_map_d(G',t,s,g) →
      ∃ j, It_map_d(L,t,s,j) ∧ ∀ c X R d Y V, rd_entry0_sat_l(t,c,Q) → rd_entry0_sat_l(t,d,Q') →
        Smdl_d(c,X,R) → Smdl_d(d,Y,V) →
        (∀ x y, rd_entry0_sat_l(x,y,f) ↔ x ∈ X ∧ rd_entry0_sat_l(x,y,j)) ∧
        (∀ x y, rd_entry0_sat_l(x,y,g) ↔ x ∈ Y ∧ rd_entry0_sat_l(x,y,j))) ∧
    (∀ i Q t s j c X R d Y V, rd_entry0_sat_l(i,Q,Qs) → It_map_d(L,t,s,j) →
      rd_entry0_sat_l(t,c,Q) → rd_entry0_sat_l(s,d,Q) → Smdl_d(c,X,R) → Smdl_d(d,Y,V) → rd_entry0_sat_l(X,Y,j)) ∧
    (∀ i G t s g k l, rd_entry0_sat_l(i,G,Gs) → It_map_d(G,t,s,g) →
      rd_entry0_sat_l(t,k,H) → rd_entry0_sat_l(s,l,H) → rd_entry0_sat_l(k,l,g)) ∧
    (∀ i G t s g k, rd_entry0_sat_l(i,G,Gs) → It_map_d(G,t,s,g) →
      rd_entry0_sat_l(t,k,H) → ∀ x ∈ k, rd_entry0_sat_l(x,x,g)) ∧
    (∀ i G t s g a b, rd_entry0_sat_l(i,G,Gs) → It_map_d(G,t,s,g) →
      rd_entry0_sat_l(t,a,As) → rd_entry0_sat_l(s,b,As) → rd_entry0_sat_l(a,b,g)) ∧
    (∀ t s, s ∈ α → t ∈ s → rd_entry0_sat_l(t,s,T)) ∧
    esp_function(H) ∧ esp_domain(α,H) ∧ esp_function(L) ∧ esp_domain(T,L) ∧
    (∀ t f, It_map_d(L,t,t,f) → ∀ x y, rd_entry0_sat_l(x,y,f) → Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧
    (∀ t k, rd_entry0_sat_l(t,k,H) → k ∈ Ω) ∧
    ∀ t s k l, t ∈ s → rd_entry0_sat_l(t,k,H) → rd_entry0_sat_l(s,l,H) → k ∈ l⟫

section Construction
variable (CM : M.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l CM
local_alias "K₀" => ZF.modelsKP Z₀
local_alias "I₀" => kp_pair_l K₀

/-- 一次收集所有已出现阶段的实际档案、模型、理想和载体并。 -/
theorem Cl_stage_columns_d.packages_l {ω Ω z α T Qs Gs H As L E : M.Domain}
    (h : Cl_stage_columns_d CM ω Ω z α T Qs Gs H As L E)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (roots : ∀ i p, Rd_entry_d i p E → Nonempty (Co_pmax_condition_d Z₀ ω Ω z p)) :
    ∃ S, Cl_stage_packages_d K₀ ω z E α Qs H As S := by
  let φ : BinarySchema 6 := {
    code := closedₛ cl_stage_package_entry_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest }
  let ρ : Env M 6 := ⟨fun i => [ω,z,E,Qs,H,As].get i,fun _ => z⟩
  have sat t r : φ.denote ρ t r ↔ Cl_stage_package_entry_d K₀ ω z E Qs H As t r :=
    readₛ cl_stage_package_entry_sat_l K₀ ..
  obtain_dep ⟨_,S,fn,read⟩ := ZFC.collect_choice_l I₀ CM φ ρ α (fun t ht => by
    obtain_dep ⟨δ,a,F,N,J,X,rows,tk,ta,charts⟩ := h.stage t ht
    let v : Fin 6 → M.Domain := fun i => [δ,a,F,N,J,X].get i
    obtain_dep ⟨r,tag⟩ := rt_tuple_exists_l K₀ v
    exact ⟨r,(sat t r).mpr ⟨v,tag,tk,ta,(cl_countable_rows_iff_l CM wf hw roots).mpr rows,charts⟩⟩)
  exact ⟨S,fn.1,fn.2.1,fun t r tr => (sat t r).mp (read t r tr)⟩

/-- 内部前段检验精确恢复原运行不变量，实际表中的每项仍可直接读回。 -/
theorem cl_stage_run_native_read_l {ω Ω z E α T Qs Gs H As L S : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (roots : ∀ i p, Rd_entry_d i p E → Nonempty (Co_pmax_condition_d Z₀ ω Ω z p))
    (native : Cl_stage_run_native_d K₀ ω Ω z E α T Qs Gs H As L S) :
    Cl_stage_run_d CM ω Ω z α T Qs Gs H As L E := by
  obtain_dep ⟨qf,qd,gf,gd,af,ad,diag,⟨_,sd,packages⟩,common,carrier,move,fix,param,lin,hf,hd,lf,ld,diagonal,small,strict⟩ := native
  refine_pack ⟨⟨⟨qf,qd⟩,⟨gf,gd⟩,⟨af,ad⟩,diag,?_,common,carrier,move,fix,param⟩,lin,⟨hf,hd⟩,⟨lf,ld⟩,diagonal,small,strict⟩
  intro t ht
  obtain_dep ⟨r,tr⟩ := (sd t).mp ht
  obtain_dep ⟨v,_,tk,ta,table,charts⟩ := packages t r tr
  exact_pack ⟨v 0,v 1,v 2,v 3,v 4,v 5,(cl_countable_rows_iff_l CM wf hw roots).mp table,tk,ta,charts⟩

theorem Cl_stage_run_d.native_l {ω Ω z E α T Qs Gs H As L : M.Domain}
    (h : Cl_stage_run_d CM ω Ω z α T Qs Gs H As L E)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (roots : ∀ i p, Rd_entry_d i p E → Nonempty (Co_pmax_condition_d Z₀ ω Ω z p)) :
    ∃ S, Cl_stage_run_native_d K₀ ω Ω z E α T Qs Gs H As L S := by
  obtain_dep ⟨S,cert⟩ := h.toCl_stage_columns_d.packages_l CM wf hw roots
  exact_pack ⟨S,h.models.1,h.models.2,h.arrows.1,h.arrows.2,h.parameters.1,h.parameters.2,h.diagram,cert,h.common,h.carrier,
    h.move,h.fix,h.parameter,h.linear,h.heights.1,h.heights.2,h.common_keys.1,h.common_keys.2,h.diagonal,h.small,h.strict⟩

/-- 已得到的末阶段行表与内部阶段码指向同一组载体和模型码。 -/
theorem Cl_stage_run_d.package_l {ω Ω z E α T Qs Gs H As L t δ a F N J X : M.Domain}
    (h : Cl_stage_run_d CM ω Ω z α T Qs Gs H As L E)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (ef : M.IsSetFunction I₀ E)
    (roots : ∀ i p, Rd_entry_d i p E → Nonempty (Co_pmax_condition_d Z₀ ω Ω z p))
    (tk : Rd_entry_d t δ H) (ta : Rd_entry_d t a As) (p : Cl_limit_row_table_d CM ω Ω z δ a E F N J X) :
    Cl_stage_package_d K₀ ω z E Qs H As t (fun j : Fin 6 => [δ,a,F,N,J,X].get j) := by
  obtain_dep ⟨k,b,F',N',J',X',old,hk,hb,chart⟩ := h.stage t ((h.heights.2 t).mpr ⟨δ,tk⟩)
  have eq := h.heights.1.2 t k δ hk tk
  have eq' := h.parameters.1.2 t b a hb ta
  subst k b
  have eq := (old.toCl_row_core_d.columns_unique_l CM p.toCl_row_core_d wf hw zero ef).1
  exact ⟨tk,ta,(cl_countable_rows_iff_l CM wf hw roots).mpr p,eq ▸ chart⟩

end Construction

end YesMetaZFC.SetTheory.Pmax
