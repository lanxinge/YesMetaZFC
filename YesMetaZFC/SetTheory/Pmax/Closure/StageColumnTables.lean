import YesMetaZFC.SetTheory.Pmax.Closure.LimitConeTable
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.LimitDiagram
import YesMetaZFC.SetTheory.InnerModel.Order.Projection

/-! # 全部迭代列的实际延长表 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

variable (b : Bool) in
private set_predicate Cl_pair_column_d / cl_pair_column_m (A R i x) in M using (Extensional M) :=
  ⟪∃ r ∈ R, rd_entry0_sat_l(i,r,A) ∧ rp_proj_sat_l[b] (r,x)⟫

/-- 有序对列投影的见证可由原函数值域界定，故只需 KP 的实际 Σ₁ 函数图。 -/
theorem cl_pair_column_l (kp : M.Models KP) {δ A : M.Domain} (fn : M.IsSetFunction (kp_pair_l kp) A)
    (dom : M.IsDomainOf (kp_pair_l kp) δ A) (b : Bool) :
    ∃ C, M.IsSetFunction (kp_pair_l kp) C ∧ M.IsDomainOf (kp_pair_l kp) δ C ∧
      ∀ i x, Rd_entry_d i x C ↔ ∃ r, Rd_entry_d i r A ∧ Rp_proj_d b r x := by
  obtain_dep ⟨R,range⟩ := rd_fun_exists_l kp .range A A A
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ cl_pair_column_m b (.bound 2) (.bound 3) (.bound 1) .newest
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (rp_proj_delta_l ..)) }
  let ψ := S1_binary.of_delta0 φ
  let ρ : Env M 2 := ⟨Fin.cases A (fun _ => R),fun _ => A⟩
  have sat i x : ψ.schema.denote ρ i x ↔ ∃ r, Rd_entry_d i r A ∧ Rp_proj_d b r x := by
    apply (S1_binary.of_delta0_sat_l φ ρ i x).trans
    apply (BinarySchema.read_open _ _ ρ i x).trans
    exact (cl_pair_column_sat_l b kp.1 ..).trans
      ⟨fun ⟨r,_,ir,rx⟩ => ⟨r,ir,rx⟩,fun ⟨r,ir,rx⟩ => ⟨r,(range r).mpr ⟨i,ir⟩,ir,rx⟩⟩
  have total i (iw : M.mem i δ) : ∃ x, ψ.schema.denote ρ i x := by
    obtain_dep ⟨r,ir⟩ := (dom i).mp iw
    obtain_dep ⟨x,hx⟩ := rp_proj_total_l kp b r
    exact ⟨x,(sat i x).mpr ⟨r,ir,hx⟩⟩
  have unique i (_ : M.mem i δ) x y (hx : ψ.schema.denote ρ i x) (hy : ψ.schema.denote ρ i y) : x = y := by
    obtain_dep ⟨r,ir,rx⟩ := (sat i x).mp hx
    obtain_dep ⟨s,is,sy⟩ := (sat i y).mp hy
    exact rp_proj_unique_l kp.1 rx (fn.2 i s r is ir ▸ sy)
  obtain_dep ⟨C,read⟩ := KP.s1_graph_l kp ψ ρ δ total unique
  have edge i x : Rd_entry_d i x C ↔ ∃ r, Rd_entry_d i r A ∧ Rp_proj_d b r x := by
    constructor
    · rintro ⟨p,tag,pC⟩
      obtain_dep ⟨j,_,y,jy,pair⟩ := (read p).mp pC
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair tag
      exact (sat _ _).mp jy
    · rintro ⟨r,ir,rx⟩
      obtain_dep ⟨p,tag⟩ := (kp_pair_l kp).total i x
      exact ⟨p,tag,(read p).mpr ⟨i,(dom i).mpr ⟨r,ir⟩,x,(sat i x).mpr ⟨r,ir,rx⟩,tag⟩⟩
  refine ⟨C,⟨fun p pC => ?_,fun i x y ix iy => ?_⟩,fun i => ?_,edge⟩
  · obtain_dep ⟨i,_,x,_,tag⟩ := (read p).mp pC
    exact ⟨i,x,tag⟩
  · obtain_dep ⟨r,ir,rx⟩ := (edge i x).mp ix
    exact unique i ((dom i).mpr ⟨r,ir⟩) x y ((sat i x).mpr ⟨r,ir,rx⟩) ((sat i y).mpr ((edge i y).mp iy))
  · exact ⟨fun iw => (total i iw).imp fun x hx => (edge i x).mpr ((sat i x).mp hx),fun ⟨x,ix⟩ => by
      obtain_dep ⟨r,ir,_⟩ := (edge i x).mp ix
      exact (dom i).mpr ⟨r,ir⟩⟩

variable (k : M.Models KP) in
private set_predicate Cl_appended_pair_d / cl_appended_pair_m (ω α η T' Qs Gs C i r) in M using k, k.1, (kp_pair_l k) :=
  ⟪∃ Q G s Q' G' e, ∃ v : 4, rd_entry0_sat_l(i,Q,Qs) ∧ rd_entry0_sat_l(i,G,Gs) ∧
    rd_entry0_sat_l(i,s,C) ∧ rt_tuple_sat_l(v,s) ∧ kpair0_sat_l(r,Q',G') ∧
    it_diagram_kp_sat_l(ω,η,T',Q',G') ∧
    (∀ t c, rd_entry0_sat_l(t,c,Q') ↔ rd_entry0_sat_l(t,c,Q) ∨
      Formula.satisfies_extensionalEq_iff_eq(t,α) ∧ Formula.satisfies_extensionalEq_iff_eq(c,v[0] )) ∧
    (∀ t u f, It_map_d(G',t,u,f) ↔ It_finish_d(α,G,v[3] ,e,t,u,f)) ∧
    (∀ x y, rd_entry0_sat_l(x,y,e) ↔ x ∈ v[1] ∧ Formula.satisfies_extensionalEq_iff_eq(x,y))⟫

/-- 用内部统一化同时延长全部列。每条箭头由原图、新对角线或实际入腿给出。 -/
theorem cl_append_column_tables_kp_l (k : M.Models KP)
    {ω α T Qs Gs η U N C B : M.Domain}
    (codes : Scode_d (kp_pair_l k) ω B) (uniform : Sc_uniform_schema_d M ω)
    (qd : M.IsDomainOf (kp_pair_l k) ω Qs) (gd : M.IsDomainOf (kp_pair_l k) ω Gs)
    (diag : ∀ i Q G, Rd_entry_d i Q Qs → Rd_entry_d i G Gs → It_diagram_d (kp_pair_l k) ω α T Q G)
    (hη : M.SuccessorOf η α) (order : It_order_d η U)
    (us : ∀ t s, Rd_entry_d t s U ↔ Rd_entry_d t s T ∨ s = α ∧ (t = α ∨ M.mem t α))
    (nd : M.IsDomainOf (kp_pair_l k) ω N) (cd : M.IsDomainOf (kp_pair_l k) ω C)
    (fans : ∀ i Q G s Y, Rd_entry_d i Q Qs → Rd_entry_d i G Gs → Rd_entry_d i s C → Rd_entry_d i Y N →
      ∃ v : Fin 4 → M.Domain, Rt_tuple_d v s ∧ v 1 = Y ∧ Smem_d (kp_pair_l k) (v 0) Y (v 2) ∧
        It_embedding_d (kp_pair_l k) ω α Q G (v 0) Y (v 2) (v 3)) :
    ∃ A B, (M.IsSetFunction (kp_pair_l k) A ∧ M.IsDomainOf (kp_pair_l k) ω A) ∧
      (M.IsSetFunction (kp_pair_l k) B ∧ M.IsDomainOf (kp_pair_l k) ω B) ∧
      ∀ i Q' G', Rd_entry_d i Q' A → Rd_entry_d i G' B →
        ∃ Q G s e, ∃ v : Fin 4 → M.Domain, Rd_entry_d i Q Qs ∧ Rd_entry_d i G Gs ∧ Rd_entry_d i s C ∧
          Rt_tuple_d v s ∧ Rd_entry_d i (v 1) N ∧ Smem_d (kp_pair_l k) (v 0) (v 1) (v 2) ∧
          It_embedding_d (kp_pair_l k) ω α Q G (v 0) (v 1) (v 2) (v 3) ∧ It_diagram_d (kp_pair_l k) ω η U Q' G' ∧
          (∀ t c, Rd_entry_d t c Q' ↔ Rd_entry_d t c Q ∨ t = α ∧ c = v 0) ∧
          (∀ t u f, It_map_d G' t u f ↔ It_finish_d α G (v 3) e t u f) ∧
          (∀ x y, Rd_entry_d x y e ↔ M.mem x (v 1) ∧ x = y) := by
  let Kp := kp_pair_l k
  let φ : BinarySchema 7 := {
    code := closedₛ cl_appended_pair_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest }
  let ρ : Env M 7 := ⟨fun i => [ω,α,η,U,Qs,Gs,C].get i,fun _ => α⟩
  have sat i r : φ.denote ρ i r ↔ ∃ Q G s Q' G' e, ∃ v : Fin 4 → M.Domain,
      Rd_entry_d i Q Qs ∧ Rd_entry_d i G Gs ∧ Rd_entry_d i s C ∧ Rt_tuple_d v s ∧ KPair_d M r Q' G' ∧
      It_diagram_d Kp ω η U Q' G' ∧
      (∀ t c, Rd_entry_d t c Q' ↔ Rd_entry_d t c Q ∨ t = α ∧ c = v 0) ∧
      (∀ t u f, It_map_d G' t u f ↔ It_finish_d α G (v 3) e t u f) ∧
      (∀ x y, Rd_entry_d x y e ↔ M.mem x (v 1) ∧ x = y) := by
    simp only [φ,schema_eval,cl_appended_pair_sat_l k,Cl_appended_pair_d]
    rfl
  obtain_dep ⟨M₀,_,fn,read⟩ := uniform φ ρ ω (fun _ h => h) (fun i iw => by
    obtain_dep ⟨Q,iq⟩ := (qd i).mp iw
    obtain_dep ⟨G,ig⟩ := (gd i).mp iw
    obtain_dep ⟨s,is⟩ := (cd i).mp iw
    obtain_dep ⟨Y,iy⟩ := (nd i).mp iw
    obtain_dep ⟨v,tag,eq,_,fan⟩ := fans i Q G s Y iq ig is iy
    obtain_dep ⟨Q',G',e,d,qs,gs,es⟩ := it_finish_diagram_kp_l k codes (diag i Q G iq ig) (fun _ ht => ht)
      (eq.symm ▸ fan) hη order us
    obtain_dep ⟨r,qr⟩ := Kp.total Q' G'
    exact ⟨r,(sat i r).mpr ⟨Q,G,s,Q',G',e,v,iq,ig,is,tag,qr,d,qs,gs,es⟩⟩)
  have mf := fn0_function_l k fn
  obtain_dep ⟨A,af,ad,av⟩ := cl_pair_column_l k mf.1 mf.2.1 false
  obtain_dep ⟨B,bf,bd,bv⟩ := cl_pair_column_l k mf.1 mf.2.1 true
  refine ⟨A,B,⟨af,ad⟩,⟨bf,bd⟩,?_⟩
  intro i Q' G' ia ib
  obtain_dep ⟨r,ir,ra⟩ := (av i Q').mp ia
  obtain_dep ⟨r',ir',rb⟩ := (bv i G').mp ib
  have rr := mf.1.2 i r' r ir' ir
  subst r'
  obtain_dep ⟨Q,G,s,Q₀,G₀,e,v,iq,ig,is,vs,tag,d,qs,gs,es⟩ := (sat i r).mp (read i r ir)
  have eqQ := (rp_proj_pair_l k.1 tag false).mp ra
  have eqG := (rp_proj_pair_l k.1 tag true).mp rb
  change Q' = Q₀ at eqQ
  change G' = G₀ at eqG
  subst Q' G'
  obtain_dep ⟨Y,iy⟩ := (nd i).mp (mf.input_mem_of_pairMember ir)
  obtain_dep ⟨w,ws,wy,sm,fan⟩ := fans i Q G s Y iq ig is iy
  have eq := rt_tuple_inj_l vs ws
  subst w
  exact_pack ⟨Q,G,s,e,v,iq,ig,is,vs,wy.symm ▸ iy,wy.symm ▸ sm,wy.symm ▸ fan,d,qs,gs,es⟩

theorem cl_append_column_tables_l
    {ω Ω z α T Qs Gs H As L E η U δ a F N J X C : M.Domain}
    (hw : M.IsOmega ω) (h : Cl_stage_columns_d CM ω Ω z α T Qs Gs H As L E)
    (hη : M.SuccessorOf η α) (order : It_order_d η U)
    (us : ∀ t s, Rd_entry_d t s U ↔ Rd_entry_d t s T ∨ s = α ∧ (t = α ∨ M.mem t α))
    (new : Cl_row_core_d CM ω Ω z δ a E F N J X) (cd : M.IsDomainOf I ω C)
    (fans : ∀ i Q G s Y, Rd_entry_d i Q Qs → Rd_entry_d i G Gs → Rd_entry_d i s C → Rd_entry_d i Y N →
      ∃ v : Fin 4 → M.Domain, Rt_tuple_d v s ∧ v 1 = Y ∧ Smem_d I (v 0) Y (v 2) ∧
        It_embedding_d I ω α Q G (v 0) Y (v 2) (v 3)) :
    ∃ A B, (M.IsSetFunction I A ∧ M.IsDomainOf I ω A) ∧ (M.IsSetFunction I B ∧ M.IsDomainOf I ω B) ∧
      ∀ i Q' G', Rd_entry_d i Q' A → Rd_entry_d i G' B →
        ∃ Q G s e, ∃ v : Fin 4 → M.Domain, Rd_entry_d i Q Qs ∧ Rd_entry_d i G Gs ∧ Rd_entry_d i s C ∧
          Rt_tuple_d v s ∧ Rd_entry_d i (v 1) N ∧ Smem_d I (v 0) (v 1) (v 2) ∧
          It_embedding_d I ω α Q G (v 0) (v 1) (v 2) (v 3) ∧ It_diagram_d I ω η U Q' G' ∧
          (∀ t c, Rd_entry_d t c Q' ↔ Rd_entry_d t c Q ∨ t = α ∧ c = v 0) ∧
          (∀ t s f, It_map_d G' t s f ↔ It_finish_d α G (v 3) e t s f) ∧
          (∀ x y, Rd_entry_d x y e ↔ M.mem x (v 1) ∧ x = y) := by
  obtain_dep ⟨_,codes⟩ := scode_exists_l I Z hw
  have uniform : Sc_uniform_schema_d M ω := by
    intro n φ ρ A _ total
    obtain_dep ⟨U,C,fn,read⟩ := ZFC.collect_choice_l I CM φ ρ A total
    exact ⟨C,U,fn0_of_function_l K fn,read⟩
  exact cl_append_column_tables_kp_l K codes uniform h.models.2 h.arrows.2 h.diagram hη order us new.models.2 cd fans

end YesMetaZFC.SetTheory.Pmax
