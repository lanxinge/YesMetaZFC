import YesMetaZFC.SetTheory.Pmax.Closure.StageRun
import YesMetaZFC.SetTheory.Pmax.Closure.SuccessorLegs

/-! # 从旧末边复合得到下一阶段的全部实际入腿 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (K : M.Models KP)
local_alias "I" => kp_pair_l K

private set_predicate Cl_last_leg_d / cl_last_leg_m (G k e t f) in M using (Extensional M) :=
  ⟪∃ g, It_map_d(G,t,k,g) ∧ It_comp_d(g,e,f)⟫

private set_predicate Cl_last_fan_row_d / cl_last_fan_row_m (ω α Qs Gs N S k i r) in M using K,K.1,I :=
  ⟪∃ Q G f, ∃ v : 4, rd_entry0_sat_l(i,Q,Qs) ∧ rd_entry0_sat_l(i,G,Gs) ∧
    rd_entry0_sat_l(i,v[1] ,N) ∧ rd_entry0_sat_l(i,f,S) ∧ rt_tuple_sat_l(v,r) ∧
    Smem_d(v[0] ,v[1] ,v[2] ) ∧ it_embedding_kp_sat_l(ω,α,Q,G,v[0] ,v[1] ,v[2] ,v[3] ) ∧
    (∀ t h, rd_entry0_sat_l(t,h,v[3] ) ↔ Cl_last_leg_d(G,k,f,t,h))⟫

/-- 祖先复合本身只需 KP。工作条件的 ω 统一化把所有列的复合表收在一起。 -/
theorem cl_successor_fans_kp_l
    {ω α T Qs Gs k N N' S : M.Domain}
    (uniform : Sc_uniform_schema_d M ω)
    (qs : M.IsSetFunction I Qs) (qd : M.IsDomainOf I ω Qs)
    (gs : M.IsSetFunction I Gs) (gd : M.IsDomainOf I ω Gs)
    (diag : ∀ i Q G, Rd_entry_d i Q Qs → Rd_entry_d i G Gs → It_diagram_d I ω α T Q G)
    (toLast : ∀ t, M.mem t α → Rd_entry_d t k T)
    (nf : M.IsSetFunction I N') (nd : M.IsDomainOf I ω N')
    (target : ∀ i A, Rd_entry_d i A N' → ∃ d V, Smem_d I d A V)
    (atLast : ∀ i Q, Rd_entry_d i Q Qs → ∃ c Y R, Rd_entry_d i Y N ∧ Rd_entry_d k c Q ∧ Smem_d I c Y R)
    (sf : M.IsSetFunction I S) (sd : M.IsDomainOf I ω S)
    (tail : ∀ i Y A f c R d V, Rd_entry_d i Y N → Rd_entry_d i A N' → Rd_entry_d i f S →
      Smem_d I c Y R → Smem_d I d A V → Smap_d I ω c d Y A f) :
    ∃ C, M.IsSetFunction I C ∧ M.IsDomainOf I ω C ∧
      ∀ i Q G r Y f, Rd_entry_d i Q Qs → Rd_entry_d i G Gs → Rd_entry_d i r C → Rd_entry_d i Y N' → Rd_entry_d i f S →
        ∃ v : Fin 4 → M.Domain, Rt_tuple_d v r ∧ v 1 = Y ∧ Smem_d I (v 0) Y (v 2) ∧
          It_embedding_d I ω α Q G (v 0) Y (v 2) (v 3) ∧
          ∀ t u, Rd_entry_d t u (v 3) ↔ ∃ g, It_map_d G t k g ∧ It_comp_d g f u := by
  let φ : BinarySchema 7 := {
    code := closedₛ cl_last_fan_row_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest }
  let ρ : Env M 7 := ⟨fun i => [ω,α,Qs,Gs,N',S,k].get i,fun _ => k⟩
  have sat i r : φ.denote ρ i r ↔ ∃ Q G f, ∃ v : Fin 4 → M.Domain,
      Rd_entry_d i Q Qs ∧ Rd_entry_d i G Gs ∧ Rd_entry_d i (v 1) N' ∧ Rd_entry_d i f S ∧ Rt_tuple_d v r ∧
      Smem_d I (v 0) (v 1) (v 2) ∧ It_embedding_d I ω α Q G (v 0) (v 1) (v 2) (v 3) ∧
      ∀ t u, Rd_entry_d t u (v 3) ↔ ∃ g, It_map_d G t k g ∧ It_comp_d g f u := by
    simp only [φ,schema_eval,cl_last_fan_row_sat_l K,Cl_last_fan_row_d]
    rfl
  obtain_dep ⟨C,_,fn,read⟩ := uniform φ ρ ω (fun _ h => h) (fun i iw => by
    obtain_dep ⟨Q,iq⟩ := (qd i).mp iw
    obtain_dep ⟨G,ig⟩ := (gd i).mp iw
    obtain_dep ⟨c,Y,R,iy,kc,src⟩ := atLast i Q iq
    obtain_dep ⟨A,ia⟩ := (nd i).mp iw
    obtain_dep ⟨d,V,dst⟩ := target i A ia
    obtain ⟨f,if₀⟩ := (sd i).mp iw
    obtain_dep ⟨P,fan,legs⟩ := cl_last_fan_kp_l K (diag i Q G iq ig) toLast kc src.1 dst.1
      (tail i Y A f c R d V iy ia if₀ src dst)
    let v : Fin 4 → M.Domain := fun k => [d,A,V,P].get k
    obtain_dep ⟨r,tag⟩ := rt_tuple_exists_l K v
    exact ⟨r,(sat i r).mpr ⟨Q,G,f,v,iq,ig,ia,if₀,tag,dst,fan,legs⟩⟩)
  have cf := fn0_function_l K fn
  refine ⟨C,cf.1,cf.2.1,fun i Q G r Y f iq ig ir iy if₀ => ?_⟩
  obtain_dep ⟨Q₀,G₀,f₀,v,iq₀,ig₀,iY,if₁,tag,sm,fan,legs⟩ := (sat i r).mp (read i r ir)
  have eq := nf.2 i (v 1) Y iY iy
  have eqQ := qs.2 i Q₀ Q iq₀ iq
  have eqG := gs.2 i G₀ G ig₀ ig
  have eqf := sf.2 i f₀ f if₁ if₀
  exact_pack ⟨v,tag,eq,eq ▸ sm,eq ▸ eqQ ▸ eqG ▸ fan,eqG ▸ eqf ▸ legs⟩

section Background
variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "L" => ZF.modelsKP Z
local_alias "J" => kp_pair_l L

theorem Cl_stage_columns_d.successor_fans_l
    {ω Ω z α T Qs Gs H As L₀ E k N β b F' N' J' X' S : M.Domain}
    (h : Cl_stage_columns_d CM ω Ω z α T Qs Gs H As L₀ E)
    (toLast : ∀ t, M.mem t α → Rd_entry_d t k T)
    (new : Cl_limit_row_table_d CM ω Ω z β b E F' N' J' X')
    (atLast : ∀ i Q, Rd_entry_d i Q Qs → ∃ c Y R, Rd_entry_d i Y N ∧ Rd_entry_d k c Q ∧ Smem_d J c Y R)
    (sf : M.IsSetFunction J S) (sd : M.IsDomainOf J ω S)
    (tail : ∀ i Y A f c R d V, Rd_entry_d i Y N → Rd_entry_d i A N' → Rd_entry_d i f S →
      Smem_d J c Y R → Smem_d J d A V → Smap_d J ω c d Y A f) :
    ∃ C, M.IsSetFunction J C ∧ M.IsDomainOf J ω C ∧
      ∀ i Q G r Y f, Rd_entry_d i Q Qs → Rd_entry_d i G Gs → Rd_entry_d i r C → Rd_entry_d i Y N' → Rd_entry_d i f S →
        ∃ v : Fin 4 → M.Domain, Rt_tuple_d v r ∧ v 1 = Y ∧ Smem_d J (v 0) Y (v 2) ∧
          It_embedding_d J ω α Q G (v 0) Y (v 2) (v 3) ∧
          ∀ t u, Rd_entry_d t u (v 3) ↔ ∃ g, It_map_d G t k g ∧ It_comp_d g f u := by
  have uniform : Sc_uniform_schema_d M ω := by
    intro n φ ρ A _ total
    obtain_dep ⟨U,C,fn,read⟩ := ZFC.collect_choice_l J CM φ ρ A total
    exact ⟨C,U,fn0_of_function_l L fn,read⟩
  apply cl_successor_fans_kp_l L uniform h.models.1 h.models.2 h.arrows.1 h.arrows.2 h.diagram toLast new.models.1 new.models.2
    ?_ atLast sf sd tail
  intro i A ia
  obtain ⟨J₀,iJ⟩ := (new.ideals.2 i).mp ((new.models.2 i).mpr ⟨A,ia⟩)
  obtain_dep ⟨d,V,_,row,_⟩ := new.theory i A J₀ ia iJ
  exact ⟨d,V,row.model⟩

end Background

end YesMetaZFC.SetTheory.Pmax
