import YesMetaZFC.SetTheory.Pmax.Closure.StageRun

/-! # 实际阶段前段列及其逐图并 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 七元组依次记录长度、序、模型列、初等箭头列、高度、参数和共同箭头。 -/
structure Cl_stage_frame_chain_d (ω Ω z α E ξ D : M.Domain) : Prop where
  index : M.IsOrdinal ξ
  frames : M.IsSetFunction I D ∧ M.IsDomainOf I ξ D
  rows : ∀ i r, Rd_entry_d i r D → ∃ v : Fin 7 → M.Domain,
    Rt_tuple_d v r ∧ M.MemberSubset (v 0) α ∧ Cl_stage_run_d CM ω Ω z (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) E
  grows : ∀ i j r s, M.mem i j → Rd_entry_d i r D → Rd_entry_d j s D →
    ∀ v w : Fin 7 → M.Domain, Rt_tuple_d v r → Rt_tuple_d w s → M.MemberSubset (v 0) (w 0) ∧
      Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6)
  cover : ∀ t, M.mem t α → ∃ i r, ∃ v : Fin 7 → M.Domain,
     Rd_entry_d i r D ∧ Rt_tuple_d v r ∧ M.mem t (v 0)

variable (k : Fin 7) in
private set_predicate Cl_frame_object_d / cl_frame_object_m (D x) in M using (Extensional M) :=
  ⟪∃ i r, ∃ v : 7, rd_entry0_sat_l(i,r,D) ∧ rt_tuple_sat_l(v,r) ∧ x ∈ v[k] ⟫

variable (k : Fin 7) in
private set_predicate Cl_frame_fiber_d / cl_frame_fiber_m (D j x) in M using (Extensional M) :=
  ⟪∃ i r F, ∃ v : 7, rd_entry0_sat_l(i,r,D) ∧ rt_tuple_sat_l(v,r) ∧ rd_entry0_sat_l(j,F,v[k] ) ∧ x ∈ F⟫

variable (k : Fin 7) in
private set_predicate Cl_frame_fiber_union_d / cl_frame_fiber_union_m (D j F) in M using (Extensional M) :=
  ⟪∀ x, x ∈ F ↔ Cl_frame_fiber_d[k] (D,j,x)⟫

/-- 取同一坐标上全部前段图的实际并。 -/
theorem cl_frame_union_graph_l (kp : M.Models KP) (sep : Sep_schema_d M)
    {D V : M.Domain} (tr : M.TransitiveSet V) (vd : M.mem D V) (k : Fin 7) :
    ∃ B, ∀ x, M.mem x B ↔ ∃ i r, ∃ v : Fin 7 → M.Domain,
      Rd_entry_d i r D ∧ Rt_tuple_d v r ∧ M.mem x (v k) := by
  let ψ : UnarySchema 1 := {code := closedₛ cl_frame_object_m k (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => D,fun _ => D⟩
  have sat x : ψ.denote ρ x ↔ Cl_frame_object_d k D x := readₛ cl_frame_object_sat_l k kp.1 ..
  obtain ⟨B,cut⟩ := sep ψ ρ V
  have owned x (hx : Cl_frame_object_d k D x) : M.mem x V := by
    obtain ⟨i,r,v,ir,tag,hx⟩ := hx
    have rV := (rd_entry_transitive_l tr vd ir).2
    exact tr (v k) (Rt_tuple_d.members_l tag tr rV k) x hx
  exact ⟨B,fun x => (cut x).trans ⟨fun h => (sat x).mp h.2,fun h => ⟨owned x h,(sat x).mpr h⟩⟩⟩

/-- 对所有行号一次收集逐列的前段并。 -/
theorem cl_frame_union_columns_l (kp : M.Models KP) (sep : Sep_schema_d M) {ω D V : M.Domain}
    (tr : M.TransitiveSet V) (vd : M.mem D V) (uniform : Sc_uniform_schema_d M ω) (k : Fin 7) :
    ∃ B, M.IsSetFunction (kp_pair_l kp) B ∧ M.IsDomainOf (kp_pair_l kp) ω B ∧
      ∀ j F, Rd_entry_d j F B →
        ∀ x, M.mem x F ↔ ∃ i r A, ∃ v : Fin 7 → M.Domain,
          Rd_entry_d i r D ∧ Rt_tuple_d v r ∧ Rd_entry_d j A (v k) ∧ M.mem x A := by
  let φ : BinarySchema 1 := {code := closedₛ cl_frame_fiber_union_m k (.bound 2) (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => D,fun _ => D⟩
  have sat j F : φ.denote ρ j F ↔ Cl_frame_fiber_union_d k D j F := readₛ cl_frame_fiber_union_sat_l k kp.1 ..
  obtain ⟨B,_,bf₀,cert⟩ := uniform φ ρ ω (fun _ h => h) (fun j _ => by
    let ψ : UnarySchema 2 := {code := closedₛ cl_frame_fiber_m k (.bound 1) (.bound 2) .newest}
    let η : Env M 2 := ⟨fun i => [D,j].get i,fun _ => j⟩
    have sat' x : ψ.denote η x ↔ Cl_frame_fiber_d k D j x := readₛ cl_frame_fiber_sat_l k kp.1 ..
    obtain ⟨F,cut⟩ := sep ψ η V
    refine ⟨F,(sat j F).mpr fun x => (cut x).trans ⟨fun h => (sat' x).mp h.2,?_⟩⟩
    intro hx
    obtain ⟨i,r,A,v,ir,tag,jA,xA⟩ := hx
    have rV := (rd_entry_transitive_l tr vd ir).2
    have av := (rd_entry_transitive_l tr (Rt_tuple_d.members_l tag tr rV k) jA).2
    exact ⟨tr A av x xA,(sat' x).mpr ⟨i,r,A,v,ir,tag,jA,xA⟩⟩)
  have bf := fn0_function_l kp bf₀
  exact ⟨B,bf.1,bf.2.1,fun j F jF => (sat j F).mp (cert j F jF)⟩

end YesMetaZFC.SetTheory.Pmax
