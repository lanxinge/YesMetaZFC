import YesMetaZFC.SetTheory.Pmax.Closure.LimitConeTable
import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealObject

/-! # 原下降链的初始行表由一个实际实数编码 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 把实际可数行表以及所用原链、档案、理想和计数图编码到同一个有根实数。 -/
theorem Cl_limit_row_table_d.real_code_l {ω Ω z δ a E F N J X : M.Domain}
    (rows : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (δΩ : M.mem δ Ω) (chain : M.IsSetFunction I E) (dom : M.IsDomainOf I ω E)
    (archive : ∀ i r, Rd_entry_d i r F → M.mem r X) :
    ∃ g p f₀ f₁ b D T k,
      M.IsSetInjectionFromTo I g X ω ∧ Rt_tuple_d (fun i : Fin 10 => [ω,z,δ,a,E,F,N,J,X,g].get i) p ∧
      Kc_index_d I ω f₀ f₁ ∧ Bc_binary_d ω b ∧ Kc_iso_d ω z f₀ f₁ b D T k p := by
  obtain_dep ⟨g,inj⟩ := rows.count
  obtain_dep ⟨e,ei⟩ := ZF.exists_identityBijection Z I ω
  have wΩ := (hΩ.2 ω (hw.isOrdinal K)).mpr ⟨e,ei.1⟩
  have reg := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,e,ei.1⟩ hΩ
  obtain_dep ⟨H,hH⟩ := ZF.h_exists_l I Z reg.isCardinal
  have wH := ZF.h_ordinal_l I Z reg.isLimitOrdinal hH wΩ
  have xH := (hH X).mpr (ZF.hmem_of_subset_l I Z reg.isLimitOrdinal rows.transitive (fun _ h => h) wΩ rows.count)
  have trH := ZF.h_transitive_l I Z hH
  have own {i Y} (iy : Rd_entry_d i Y N) : M.mem Y X := by
    have iw := (rows.models.2 i).mpr ⟨Y,iy⟩
    obtain_dep ⟨j,s,jw⟩ := hw.1.2 i iw
    obtain_dep ⟨W,jW⟩ := (rows.models.2 j).mp jw
    obtain_dep ⟨U,jU⟩ := (rows.ideals.2 j).mp jw
    obtain_dep ⟨V,iV⟩ := (rows.ideals.2 i).mp iw
    exact (rows.union Y).mpr ⟨j,jw,W,jW,(rows.link s.predecessor_mem iy iV jW jU).1⟩
  have old {i p} (ip : Rd_entry_d i p E) : M.mem p X := by
    have iw := (dom i).mpr ⟨p,ip⟩
    obtain_dep ⟨j,s,jw⟩ := hw.1.2 i iw
    obtain_dep ⟨Y,iy⟩ := (rows.models.2 i).mp iw
    obtain_dep ⟨W,jW⟩ := (rows.models.2 j).mp jw
    obtain_dep ⟨V,iV⟩ := (rows.ideals.2 i).mp iw
    obtain_dep ⟨U,jU⟩ := (rows.ideals.2 j).mp jw
    obtain_dep ⟨_,_,_,q,r,v,iq,count,_⟩ := rows.link s.predecessor_mem iy iV jW jU
    obtain_dep ⟨_,_,_,work,_⟩ := rows.theory j W U jW jU
    have eq := chain.2 i q p iq ip
    exact (rows.union p).mpr ⟨j,jw,W,jW,eq ▸ count.mem_l work.transitive⟩
  have ideal {i V} (iv : Rd_entry_d i V J) : M.mem V X := by
    have iw := (rows.ideals.2 i).mpr ⟨V,iv⟩
    obtain_dep ⟨Y,iy⟩ := (rows.models.2 i).mp iw
    obtain_dep ⟨_,_,_,work,_⟩ := rows.theory i Y V iy iv
    exact (rows.union V).mpr ⟨i,iw,Y,iy,work.ideal_mem⟩
  have graph {A : M.Domain} (af : M.IsSetFunction I A) (ad : M.IsDomainOf I ω A)
      (values : ∀ i u, Rd_entry_d i u A → M.mem u X) : M.mem A H :=
    ZFC.h_function_l CM hw reg wΩ hH wH ⟨af,ad,fun i iw => ((ad i).mp iw).imp
      fun u iu => ⟨trH X xH u (values i u iu),iu⟩⟩
  have EH := graph chain dom (fun _ _ => old)
  have FH := graph rows.archives.1 rows.archives.2 archive
  have NH := graph rows.models.1 rows.models.2 (fun _ _ => own)
  have JH := graph rows.ideals.1 rows.ideals.2 (fun _ _ => ideal)
  have gH := ZFC.h_function_l CM hw reg wΩ hH xH (inj.1.mono_target_l I (trH ω wH))
  obtain_dep ⟨o,oz,ow⟩ := hw.1.1
  have zw : M.mem z ω := Z.1.eq_of_same_members o z (fun x => iff_of_false (oz x) (zero x)) ▸ ow
  have zH := trH ω wH z zw
  obtain_dep ⟨Y,iY⟩ := (rows.models.2 z).mp zw
  obtain_dep ⟨V,iV⟩ := (rows.ideals.2 z).mp zw
  have aY := (rows.toCl_row_core_d.parameter_l CM wf hw iY iV).1
  have aH := trH X xH a ((rows.union a).mpr ⟨z,zw,Y,iY,aY⟩)
  have δH := ZF.h_ordinal_l I Z reg.isLimitOrdinal hH δΩ
  let v : Fin 10 → M.Domain := fun i => [ω,z,δ,a,E,F,N,J,X,g].get i
  obtain_dep ⟨p,code⟩ := rt_tuple_exists_l K v
  have cells : ∀ i, M.mem (v i) H := by
    intro i
    exact Fin.cases wH (Fin.cases zH (Fin.cases δH (Fin.cases aH (Fin.cases EH (Fin.cases FH (Fin.cases NH (Fin.cases JH (Fin.cases xH (Fin.cases gH (fun i => Fin.elim0 i)))))))))) i
  have pH := co_hchi_tuple_l CM hw reg wΩ hH code cells
  obtain_dep ⟨T,h,cover⟩ := (kc_cover_hmem_l Z hΩ wΩ).mpr ((hH p).mp pH)
  obtain_dep ⟨f₀,f₁,index⟩ := kc_index_exists_l Z hw
  obtain_dep ⟨b,D,k,bin,iso⟩ := kc_object_encode_l Z hw zw index cover
  exact_pack ⟨g,p,f₀,f₁,b,D,T,k,inj,code,index,bin,iso⟩

/-- 从原严格下降链构造并编码初始行表。 -/
theorem cl_descending_table_real_l {ω Ω z E : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (chain : M.IsSetFunction I E) (dom : M.IsDomainOf I ω E)
    (step : ∀ {i j p q}, M.SuccessorOf j i → Rd_entry_d i p E → Rd_entry_d j q E →
      ∃ (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q), Co_pmax_lt_d Z P Q) :
    ∃ δ a F N J X g p f₀ f₁ b D T k,
      M.IsLimitOrdinal δ ∧ M.mem δ Ω ∧ Cl_limit_row_table_d CM ω Ω z δ a E F N J X ∧
      M.IsSetInjectionFromTo I g X ω ∧ Rt_tuple_d (fun i : Fin 10 => [ω,z,δ,a,E,F,N,J,X,g].get i) p ∧
      Kc_index_d I ω f₀ f₁ ∧ Bc_binary_d ω b ∧ Kc_iso_d ω z f₀ f₁ b D T k p := by
  obtain_dep ⟨δ,a,F,N,J,X,lim,δΩ,rows,_,_,archive⟩ := cl_descending_limit_table_l CM wf hw zero hΩ chain dom step
  obtain_dep ⟨g,p,f₀,f₁,b,D,T,k,inj,code,index,bin,iso⟩ :=
    rows.real_code_l CM wf hw zero hΩ δΩ chain dom archive
  exact_pack ⟨δ,a,F,N,J,X,g,p,f₀,f₁,b,D,T,k,lim,δΩ,rows,inj,code,index,bin,iso⟩

end YesMetaZFC.SetTheory.Pmax
