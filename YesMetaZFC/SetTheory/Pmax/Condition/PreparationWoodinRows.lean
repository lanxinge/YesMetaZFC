import YesMetaZFC.SetTheory.Pmax.Condition.PreparationWoodinSemiproper

/-! # 将安全首段的全部行求值为实际可数列 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

variable (J : kpair_convention_l.Interpretation M) in
private set_predicate Co_safe_select_d / co_safe_select_m (ω κ b k δ E B R A n t) in M
    using J, (Extensional M) :=
  ⟪∃ U, rd_entry0_sat_l(n,U,A) ∧ Co_safe_name_d(ω,κ,b,k,δ,E,B,R,U,t)⟫

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 地面实际选择图与首段的名称求值图合成。每个值落在半适当性核中，
    且逐成员仍读取原阵列的同一条首段名称。 -/
theorem co_safe_rows_array_l {ω κ b k δ E B R A : M.Domain}
    (rows : Co_safe_rows_d I ω κ b k δ E B R A)
    (total : ∀ n, M.mem n ω → ∃ U, Rd_entry_d n U A)
    (O : Cond_order_d M B R B) {G : M.Domain → Prop} (g : Generic_d M B R B G) (bg : G b)
    (ck : Check_d M b κ k)
    (e : M.Domain → (extension_l M Z B R B G).Domain) (ei : Function.Injective e)
    (ef : ∀ x y, (extension_l M Z B R B G).mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)
    (ev : ∀ x t, Check_d M b x t → Qval_d M B R B G t (e x))
    {ℓ W : (extension_l M Z B R B G).Domain}
    (lim : (extension_l M Z B R B G).IsLimitOrdinal ℓ)
    (kℓ : (extension_l M Z B R B G).mem (e κ) ℓ)
    (rank : V_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))) ℓ W) :
    let F := extension_l M Z B R B G
    let J := kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))
    ∃ L : F.Domain, F.IsSetFunctionFromTo J L (e ω) W ∧
      ∀ n Y, Rd_entry_d n Y L → Ns_predense_fam_d (e κ) Y ∧ Sp_semiproper_d J (e ω) (e κ) Y ∧
        ∃ m U, M.mem m ω ∧ e m = n ∧ Rd_entry_d m U A ∧
          ∀ x, F.mem x Y ↔ ∃ β τ, M.mem β δ ∧ Rd_entry_d β τ U ∧ Qval_d M B R B G τ x := by
  intro F J
  let ZE := preserves_zf_l O Z g
  let ρ : Env M 9 := ⟨fun i => [ω,κ,b,k,δ,E,B,R,A].get i,fun _ => A⟩
  let φ : BinarySchema 9 := {
    code := closedₛ co_safe_select_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
      (.bound 8) (.bound 9) (.bound 10) (.bound 1) .newest }
  have read n t : φ.denote ρ n t ↔ Co_safe_select_d I ω κ b k δ E B R A n t :=
    readₛ co_safe_select_sat_l I Z.1 ((ρ.push n).push t) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 1) .newest
  obtain ⟨f,ff,fs⟩ := ZFC.uniformize_formula_l I CM φ ρ (X := ω) (Y := E) (fun n nω => by
    obtain ⟨U,nU⟩ := total n nω
    obtain ⟨t,V,cert⟩ := rows n nω U nU
    exact ⟨t,cert.2.1,(read n t).mpr ⟨U,nU,V,cert⟩⟩)
  obtain ⟨D,d⟩ := ZF.exists_range_of_setFunction Z I ff.1 ff.2.1
  have fD : M.IsSetFunctionFromTo I f ω D :=
    ⟨ff.1,ff.2.1,fun n hn => (ff.2.2 n hn).imp fun t h => ⟨(d t).mpr ⟨n,h.2⟩,h.2⟩⟩
  have source {n t} (nt : Rd_entry_d n t f) :=
    (read n t).mp (fs n t nt)
  have ds t (tD : M.mem t D) : Name_d M B t := by
    obtain ⟨n,h⟩ := (d t).mp tD
    obtain ⟨_,_,_,_,_,_,nt,_⟩ := source h
    exact nt
  obtain ⟨T,tRel,tRead⟩ := ng_graph_l O Z g (g.proper b bg).1 ds e ev
  obtain ⟨P,pow⟩ := ZF.exists_powerSet ZE (e κ)
  have pW := v_power_mem_l J rank lim (ZF.v_ordinal_mem_l J ZE rank kℓ) pow
  have eval {t} (ht : M.mem t D) :
      ∃ Y : F.Domain, F.mem Y W ∧ Qval_d M B R B G t Y := by
    obtain ⟨n,nt⟩ := (d t).mp ht
    obtain ⟨_,_,cert⟩ := source nt
    obtain ⟨Y,vY,pY,_,_⟩ := co_safe_row_value_l CM cert O g bg ck e ev
    exact ⟨Y,v_subset_mem_l J rank pW (fun x hx => (pow x).mpr (pY.1 x hx)),vY⟩
  have fnT : F.IsSetFunctionFromTo J T (e D) W := by
    refine ⟨⟨tRel,?_⟩,?_,?_⟩
    · intro x y z hxy hxz
      obtain ⟨s,_,sx,vy⟩ := (tRead x y).mp hxy
      obtain ⟨t,_,tx,vz⟩ := (tRead x z).mp hxz
      exact qval_unique_l vy ((ei (sx.trans tx.symm)).symm ▸ vz)
    · intro x
      constructor
      · intro xD
        obtain ⟨t,td,rfl⟩ := (ef D x).mp xD
        obtain ⟨Y,_,vY⟩ := eval td
        exact ⟨Y,(tRead _ _).mpr ⟨t,td,rfl,vY⟩⟩
      · rintro ⟨y,h⟩
        obtain ⟨t,td,rfl,_⟩ := (tRead x y).mp h
        exact (ef D (e t)).mpr ⟨t,td,rfl⟩
    · intro x xD
      obtain ⟨t,td,rfl⟩ := (ef D x).mp xD
      obtain ⟨Y,yW,vY⟩ := eval td
      exact ⟨Y,yW,(tRead _ _).mpr ⟨t,td,rfl,vY⟩⟩
  have ff' : F.IsSetFunctionFromTo J (e f) (e ω) (e D) := image_function_l e ei ef fD
  obtain ⟨L,lf,comp⟩ := SetTheory.ZF.exists_compositionFunction ZE J ff' fnT
  refine ⟨L,lf,fun n Y nY => ?_⟩
  obtain ⟨_,v,nv,vY⟩ := (comp n Y).mp nY
  obtain ⟨m,t,h,rfl,rfl⟩ := (image_entries_l e ef ff.1.1 n v).mp nv
  obtain ⟨s,_,st,Yval⟩ := (tRead (e t) Y).mp vY
  have Yval' : Qval_d M B R B G t Y := ei st ▸ Yval
  obtain ⟨U,nU,cert⟩ := source h
  obtain ⟨Y',vY',pred,semip,exactRow⟩ := co_safe_row_value_l CM cert O g bg ck e ev
  have eq : Y' = Y := qval_unique_l vY' Yval'
  exact ⟨eq ▸ pred,eq ▸ semip,m,U,ff.input_mem_of_pairMember h,rfl,nU,eq ▸ exactRow⟩

end YesMetaZFC.SetTheory.Pmax
