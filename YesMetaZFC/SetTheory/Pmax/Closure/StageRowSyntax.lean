import YesMetaZFC.SetTheory.Pmax.Closure.LimitRowTable

/-! # 阶段行表的内部公式与实际档案恢复 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
/-- 晚行真正拥有早行的计数注入、根条件的 HC 证书及完整档案。 -/
set_predicate Cl_stage_link_record_d / cl_stage_link_record_m (ω z δ a E i Y W L U) in M using K,K.1 :=
  ⟪Y ∈ W ∧ Co_ns_trace0_d(L,Y,U) ∧ (∃ f ∈ W, Co_inj0_d(Y,δ,f)) ∧
    ∃ p, ∃ r ∈ W, ∃ T ∈ W, ∃ f ∈ W, ∃ v : 19,
      rd_entry0_sat_l(i,p,E) ∧ Kc_cover_d(ω,T,f,p) ∧ rt_tuple_sat_l(v,r) ∧ Cl_limit_record_d(ω,z,δ,a,p,v) ∧
      Formula.satisfies_extensionalEq_iff_eq(v[12] ,Y) ∧ Formula.satisfies_extensionalEq_iff_eq(v[15] ,L)⟫

section Read
variable (K : M.Models KP)
local_alias "I" => kp_pair_l K

/-- 档案表与末行、末理想的逐项投影都由背景模型中的同一公式检验。 -/
set_predicate Cl_stage_rows_native_d / cl_stage_rows_m (ω z δ a E F N J X) in M using K,K.1,I :=
  ⟪esp_function(F) ∧ esp_domain(ω,F) ∧ esp_function(N) ∧ esp_domain(ω,N) ∧ esp_function(J) ∧ esp_domain(ω,J) ∧
    (∀ i r, rd_entry0_sat_l(i,r,F) → ∃ p, ∃ v : 19, rd_entry0_sat_l(i,p,E) ∧
      rt_tuple_sat_l(v,r) ∧ Cl_limit_record_d(ω,z,δ,a,p,v) ∧
      rd_entry0_sat_l(i,v[12] ,N) ∧ rd_entry0_sat_l(i,v[15] ,J)) ∧
    (∀ i j Y W L U, i ∈ j → rd_entry0_sat_l(i,Y,N) → rd_entry0_sat_l(i,L,J) →
      rd_entry0_sat_l(j,W,N) → rd_entry0_sat_l(j,U,J) → Cl_stage_link_record_d(ω,z,δ,a,E,i,Y,W,L,U)) ∧
    ∀ x, x ∈ X ↔ ∃ i ∈ ω, ∃ Y, rd_entry0_sat_l(i,Y,N) ∧ x ∈ Y⟫

set_predicate Cl_countable_rows_native_d / cl_countable_rows_m (ω z δ a E F N J X) in M using K,K.1 :=
  ⟪Cl_stage_rows_native_d(ω,z,δ,a,E,F,N,J,X) ∧ ∃ f, Co_inj0_d(X,ω,f)⟫

end Read

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 直接从原下降链的相邻加强取得每个实际条件码的根。 -/
theorem cl_chain_condition_roots_l {ω Ω z E : M.Domain}
    (hw : M.IsOmega ω) (dom : M.IsDomainOf I ω E)
    (step : ∀ {i j p q}, M.SuccessorOf j i → Rd_entry_d i p E → Rd_entry_d j q E →
      ∃ (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q), Co_pmax_lt_d Z P Q) :
    ∀ i p, Rd_entry_d i p E → Nonempty (Co_pmax_condition_d Z ω Ω z p) := by
  intro i p ip
  obtain_dep ⟨j,s,jw⟩ := hw.1.2 i ((dom i).mpr ⟨p,ip⟩)
  obtain_dep ⟨q,jq⟩ := (dom j).mp jw
  obtain_dep ⟨P,_,_⟩ := step s ip jq
  exact ⟨P⟩

theorem Cl_row_core_d.native_table_l {ω Ω z δ a E F N J X : M.Domain}
    (h : Cl_row_core_d CM ω Ω z δ a E F N J X) : Cl_stage_rows_native_d K ω z δ a E F N J X := by
  refine_pack ⟨h.archives.1,h.archives.2,h.models.1,h.models.2,h.ideals.1,h.ideals.2,?_,?_,h.union⟩
  · intro i r ir
    have iw := (h.archives.2 i).mpr ⟨r,ir⟩
    obtain_dep ⟨Y,iy⟩ := (h.models.2 i).mp iw
    obtain_dep ⟨L,il⟩ := (h.ideals.2 i).mp iw
    obtain_dep ⟨p,_,s,v,ip,is,tag,check,hy,hl⟩ := h.row i Y L iy il
    exact_pack ⟨p,v,ip,h.archives.1.2 i s r is ir ▸ tag,check,hy.symm ▸ iy,hl.symm ▸ il⟩
  · intro i j Y W L U ij iy il jw ju
    obtain_dep ⟨yW,trace,⟨f,fW,inj⟩,p,r,v,ip,⟨T,tW,g,gW,c⟩,rW,tag,check,vy,vL⟩ := h.link ij iy il jw ju
    exact_pack ⟨yW,trace,⟨f,fW,(co_inj0_iff_l K).mpr inj⟩,p,r,rW,T,tW,g,gW,v,ip,c,tag,check,vy,vL⟩

theorem Cl_limit_row_table_d.native_table_l {ω Ω z δ a E F N J X : M.Domain}
    (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X) : Cl_countable_rows_native_d K ω z δ a E F N J X := by
  obtain_dep ⟨f,hf⟩ := h.count
  exact ⟨h.toCl_row_core_d.native_table_l CM,f,(co_inj0_iff_l K).mpr hf⟩

/-- 内部检查通过后，以原条件的根腿恢复真正的行理论、原生高度和晚行截面。 -/
theorem cl_stage_rows_iff_l {ω Ω z δ a E F N J X : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (roots : ∀ i p, Rd_entry_d i p E → Nonempty (Co_pmax_condition_d Z ω Ω z p)) :
    Cl_stage_rows_native_d K ω z δ a E F N J X ↔ Cl_row_core_d CM ω Ω z δ a E F N J X := by
  constructor
  · rintro ⟨ff,fd,nf,nd,jf,jd,valid,links,union⟩
    have row i Y L (iy : Rd_entry_d i Y N) (il : Rd_entry_d i L J) :
        ∃ p, ∃ _ : Co_pmax_condition_d Z ω Ω z p, ∃ r, ∃ v : Fin 19 → M.Domain,
          Rd_entry_d i p E ∧ Rd_entry_d i r F ∧ Rt_tuple_d v r ∧ Cl_limit_record_d ω z δ a p v ∧
            v 12 = Y ∧ v 15 = L := by
      obtain_dep ⟨r,ir⟩ := (fd i).mp ((nd i).mpr ⟨Y,iy⟩)
      obtain_dep ⟨p,v,ip,tag,check,iv,il₀⟩ := valid i r ir
      obtain ⟨P⟩ := roots i p ip
      exact_pack ⟨p,P,r,v,ip,ir,tag,check,nf.2 i _ _ iv iy,jf.2 i _ _ il₀ il⟩
    refine_pack ⟨⟨ff,fd⟩,⟨nf,nd⟩,⟨jf,jd⟩,?_,row,?_,?_,union,?_⟩
    · intro i r ir
      obtain_dep ⟨p,v,ip,tag,check,_,_⟩ := valid i r ir
      exact ⟨p,v,ip,tag,check⟩
    · intro i Y L iy il
      obtain_dep ⟨p,P,_,v,_,_,_,check,hy,hl⟩ := row i Y L iy il
      exact hy ▸ hl ▸ cl_limit_record_theory_l Z wf hw P check
    · intro i j Y W L U ij iy il jw ju
      obtain_dep ⟨yW,trace,⟨f,fW,inj⟩,p,r,rW,T,tW,g,gW,v,ip,c,tag,record,vy,vL⟩ := links i j Y W L U ij iy il jw ju
      exact_pack ⟨yW,trace,⟨f,fW,(co_inj0_iff_l K).mp inj⟩,p,r,v,ip,⟨T,tW,g,gW,c⟩,rW,tag,record,vy,vL⟩
    · intro x hx y yx
      obtain_dep ⟨i,iw,Y,iy,xY⟩ := (union x).mp hx
      obtain_dep ⟨L,iL⟩ := (jd i).mp iw
      obtain_dep ⟨p,P,_,v,_,_,_,check,hy,hL⟩ := row i Y L iy iL
      obtain_dep ⟨_,_,_,src,_⟩ := cl_limit_record_theory_l Z wf hw P check
      have tr : M.TransitiveSet Y := hy ▸ src.transitive
      exact (union y).mpr ⟨i,iw,Y,iy,tr x xY y yx⟩
  · exact fun h => h.native_table_l CM

theorem cl_countable_rows_iff_l {ω Ω z δ a E F N J X : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (roots : ∀ i p, Rd_entry_d i p E → Nonempty (Co_pmax_condition_d Z ω Ω z p)) :
    Cl_countable_rows_native_d K ω z δ a E F N J X ↔ Cl_limit_row_table_d CM ω Ω z δ a E F N J X := by
  exact ⟨fun ⟨a,f,hf⟩ => ⟨(cl_stage_rows_iff_l CM wf hw roots).mp a,⟨f,(co_inj0_iff_l K).mp hf⟩⟩,
    fun h => h.native_table_l CM⟩

/-- 同一原链及同一末坐标决定实际模型列、理想列及载体并。 -/
theorem Cl_row_core_d.columns_unique_l {ω Ω z δ a E F N J X F' N' J' X' : M.Domain}
    (h : Cl_row_core_d CM ω Ω z δ a E F N J X) (k : Cl_row_core_d CM ω Ω z δ a E F' N' J' X')
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (ef : M.IsSetFunction I E) :
    N = N' ∧ J = J' ∧ X = X' := by
  have match_at {i Y V L U : M.Domain} (iy : Rd_entry_d i Y N) (iv : Rd_entry_d i V N')
      (il : Rd_entry_d i L J) (iu : Rd_entry_d i U J') : Y = V ∧ L = U := by
    obtain_dep ⟨p,P,_,v,ip,_,_,cv,vy,vl⟩ := h.row i Y L iy il
    obtain_dep ⟨q,_,_,w,iq,_,_,cw,wv,wu⟩ := k.row i V U iv iu
    have eq := ef.2 i q p iq ip
    subst q
    obtain_dep ⟨_,root⟩ := P.row_l Z wf hw
    obtain_dep ⟨_,_,_,_,_,_,ey,_,_,el⟩ := cl_limit_record_eq_l Z wf hw zero P root cv cw
    exact ⟨vy.symm.trans (ey.trans wv),vl.symm.trans (el.trans wu)⟩
  have carrier i Y : Rd_entry_d i Y N ↔ Rd_entry_d i Y N' := by
    constructor
    · intro iy
      have iw := (h.models.2 i).mpr ⟨Y,iy⟩
      obtain_dep ⟨V,iv⟩ := (k.models.2 i).mp iw
      obtain_dep ⟨L,il⟩ := (h.ideals.2 i).mp iw
      obtain_dep ⟨U,iu⟩ := (k.ideals.2 i).mp iw
      exact (match_at iy iv il iu).1.symm ▸ iv
    · intro iv
      have iw := (k.models.2 i).mpr ⟨Y,iv⟩
      obtain_dep ⟨V,iy⟩ := (h.models.2 i).mp iw
      obtain_dep ⟨L,il⟩ := (h.ideals.2 i).mp iw
      obtain_dep ⟨U,iu⟩ := (k.ideals.2 i).mp iw
      exact (match_at iy iv il iu).1 ▸ iy
  have ideal i L : Rd_entry_d i L J ↔ Rd_entry_d i L J' := by
    constructor
    · intro il
      have iw := (h.ideals.2 i).mpr ⟨L,il⟩
      obtain_dep ⟨Y,iy⟩ := (h.models.2 i).mp iw
      obtain_dep ⟨U,iu⟩ := (k.ideals.2 i).mp iw
      exact (match_at iy ((carrier i Y).mp iy) il iu).2.symm ▸ iu
    · intro iu
      have iw := (k.ideals.2 i).mpr ⟨L,iu⟩
      obtain_dep ⟨Y,iy⟩ := (h.models.2 i).mp iw
      obtain_dep ⟨U,il⟩ := (h.ideals.2 i).mp iw
      exact (match_at iy ((carrier i Y).mp iy) il iu).2 ▸ il
  have n := h.models.1.1.eq_of_pairMember_iff Z.1 k.models.1.1 carrier
  have j := h.ideals.1.1.eq_of_pairMember_iff Z.1 k.ideals.1.1 ideal
  exact ⟨n,j,Z.1.eq_of_same_members X X' (fun x => (h.union x).trans (n.symm ▸ (k.union x).symm))⟩

end YesMetaZFC.SetTheory.Pmax
