import YesMetaZFC.SetTheory.Pmax.Closure.CriticalSharpNSCompare
import YesMetaZFC.Model.SetTheory.ProjectReflection
import YesMetaZFC.Model.Forcing.Extension.Generic
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut

/-! # 后一不可分辨元与规范函数在地面俱乐部上相同 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Ideal LargeCardinal Stationary Model.Forcing.Internal
open Definitional.Project.FirstOrderSemantics
universe u
variable {M : Structure.{u}}

section Syntax
variable (z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)

/-- 同一个序数同时是后一不可分辨元和原双射初段的实际序型。 -/
set_predicate Cl_e1_agree_d / cl_e1_agree_m (i C γ π) in M using z, (ZF.modelsKP z) :=
  ⟪∃ a, Cl_ind_next_d(C,i,a) ∧ cl_otp_sat_l(i,γ,π,a)⟫

set_predicate Cl_e1_club_d / cl_e1_club_m (Ω C γ π) in M using z :=
  ⟪∃ D, Oc_club_d(Ω,D) ∧ ∀ i ∈ D, Cl_e1_agree_d(i,C,γ,π)⟫

/-- 所有实际见证作为同一组参数反射，包含原测度源、两张枚举图及短项截口。 -/
set_predicate Cl_e1_input_d / cl_e1_input_m (ω Ω κ c X B e H R j K₀ ℓ θ γ C π) in M using z, I, z.1 :=
  ⟪Formula.satisfies_isOmega_iff(ω) ∧ Formula.satisfies_isOrdinal_iff(Ω) ∧
    (∀ α, Formula.satisfies_isOrdinal_iff(α) → (α ∈ Ω ↔ Formula.satisfies_cardinalLessOrEqual_iff(α,ω))) ∧
    ω ∈ Ω ∧ Ω ∈ κ ∧ Ep_window_source_d(ω,c,X,B,κ,e,H,R) ∧ Formula.satisfies_cardinalLessOrEqual_iff(B,ω) ∧
    Ep_ordinal_windows_d(ω,c,X,B,B,κ,e,j) ∧ Formula.satisfies_isBijectionFromTo_iff(j,κ,K₀) ∧
    Formula.satisfies_isNormalOrdinalSequence_iff(j,κ) ∧ (∀ i ∈ Ω, ∀ a, rd_entry0_sat_l(i,a,j) → a ∈ Ω) ∧
    Oc_club_d(Ω,C) ∧ (∀ a, a ∈ C ↔ a ∈ K₀ ∧ a ∈ Ω) ∧
    Formula.satisfies_isOrdinalAddition_iff(ℓ,Ω,ω) ∧ Formula.satisfies_isLimitOrdinal_iff(ℓ) ∧ ℓ ∈ κ ∧ θ ∈ ℓ ∧
    Formula.satisfies_isSuccessor_iff(θ,Ω) ∧ rd_entry0_sat_l(θ,γ,j) ∧ Formula.satisfies_isBijectionFromTo_iff(π,Ω,γ)⟫

end Syntax

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 每个实际正规 NS 泛型都包含一块原函数逐点同值的正集。 -/
theorem Cl_e1_input_d.generic_agree_l {ω Ω κ c X B e H R j K₀ ℓ θ γ C π J Q RQ : M.Domain} {U : M.Domain → Prop}
    (in₀ : Cl_e1_input_d Z ω Ω κ c X B e H R j K₀ ℓ θ γ C π) (wf : WellFounded M.mem)
    (ns : Ns_ideal_d Ω J) (pos : Id_pos_carrier_d Ω J Q)
    (order : ∀ a b, Entry_d M a b RQ ↔ M.mem a Q ∧ M.mem b Q ∧ M.MemberSubset a b)
    (gen : Generic_d M Q RQ Q U) :
    ∃ _hU : Nu_filter_d Ω U, ∃ A, U A ∧ ∀ i, M.mem i A → Cl_e1_agree_d i C γ π := by
  obtain_dep ⟨hw,oΩ,ho,wΩ,Ωκ,src,smallB,win,jb,normal,small,club,Cread,sum,ll,ℓκ,θℓ,succ,θγ,πb⟩ := in₀
  have hΩ : M.IsHartogsNumber I Ω ω := ⟨oΩ,ho⟩
  have reg := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,
    ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ hΩ
  have oκ := normal.1.1.1.1
  have oγ := normal.1.1.2 θ (jb.1.1.input_mem_of_pairMember θγ) γ θγ
  have standard := (std_omega_acc_iff_l K hw).mp (wf.apply ω)
  obtain_dep ⟨hU,s,f,g,native,diag,fr,gr,_,os,seed,_,of,og,G,gt,grange,gm⟩ :=
    cl_ns_raw_functions_l CM hw hΩ reg wΩ club oγ πb ns pos order gen
  have pair : Cl_ns_em_pair_d CM hU ω B κ j θ ℓ γ s f := by
    obtain_dep ⟨V,Vread,pair⟩ := win ℓ ℓκ ll
    obtain_dep ⟨b,P,h,θb,pr,hb,hm⟩ := pair θ θℓ γ θγ
    exact_pack ⟨X,c,R,e,H,V,b,P,h,src,θb,Vread,pr,hb,hm,
      cl_ns_em_window_l CM hU hw reg wΩ oκ Ωκ jb normal (fun i a hi => small i hi a) Cread diag fr win src smallB standard
        sum ℓκ θℓ succ ⟨os,seed⟩ ns pos order gen⟩
  obtain_dep ⟨_,ft,frange,fm⟩ := cl_ns_em_cut_l CM hU standard ℓκ pair
  have eq := cl_cut_eq_l (ZFC.models_zf_l native).1 wf of.transitive og.transitive frange grange ft
    (fun x hx => (gt x hx).imp fun _ h => h.2) fm gm
  obtain_dep ⟨A,hA,agree⟩ := (cl_ns_rep_eq_l CM hU f g).mpr eq
  exact ⟨hU,A,hA,fun i hi => (agree i hi).imp fun a ha => ⟨((fr i a).mp ha.1).2,((gr i a).mp ha.2).2⟩⟩

/-- 先在实际可数的反例背景中用正条件纳入差集，然后由原始商中的同值推出交点矛盾。 -/
private theorem Cl_e1_input_d.countable_club_l {ω Ω κ c X B e H R j K₀ ℓ θ γ C π : M.Domain}
    (in₀ : Cl_e1_input_d Z ω Ω κ c X B e H R j K₀ ℓ θ γ C π) (wf : WellFounded M.mem)
    (u : Nat → M.Domain) (onto : Function.Surjective u) : Cl_e1_club_d Ω C γ π := by
  classical
  let φ : UnarySchema 3 := {code := closedₛ .neg (cl_e1_agree_m .newest (.bound 1) (.bound 2) (.bound 3))}
  let ρ : Env M 3 := ⟨Fin.cases C (Fin.cases γ fun _ => π),fun _ => Ω⟩
  have sat i : φ.denote ρ i ↔ ¬ Cl_e1_agree_d i C γ π := by
    apply (UnarySchema.read_open _ _ ρ i).trans
    exact (Formula.satisfies_neg_iff (ρ.push i) _).trans (not_congr (cl_e1_agree_sat_l Z (ρ.push i) ..))
  obtain_dep ⟨D,ds⟩ := ZF.separation_exists_d Z φ ρ Ω
  have df i := (ds i).trans (and_congr_right fun _ => sat i)
  obtain_dep ⟨J,ns⟩ := ns_ideal_exists_l Z Ω
  by_cases dj : M.mem D J
  · obtain_dep ⟨_,E,ec,dis⟩ := (ns D).mp dj
    exact ⟨E,ec,fun i hi => Classical.byContradiction (fun no => dis i ((df i).mpr ⟨ec.1.1 i hi,no⟩) hi)⟩
  · obtain_dep ⟨Q,pos⟩ := id_pos_carrier_exists_l Z Ω J
    obtain_dep ⟨RQ,order,porder,_⟩ := id_quotient_order_l K Q
    have dq := (pos D).mpr ⟨fun i hi => ((df i).mp hi).1,dj⟩
    obtain_dep ⟨U,gen,du⟩ := internal_generic_l porder u onto dq (fun eq => KP.mem_irrefl_d K Q (eq ▸ dq))
    obtain_dep ⟨hU,A,au,agree⟩ := Cl_e1_input_d.generic_agree_l CM in₀ wf ns pos order gen
    obtain_dep ⟨D',du',dD,dA⟩ := hU.directed D A du au
    obtain_dep ⟨i,hi⟩ := hU.proper D' du'
    exact (((df i).mp (dD i hi)).2 (agree i (dA i hi))).elim

/-- 可数反射只用于取得假定差集之上的泛型。回到原地面时保持原 π、原俱乐部和两个原函数。 -/
theorem Cl_e1_input_d.club_l {ω Ω κ c X B e H R j K₀ ℓ θ γ C π : M.Domain}
    (in₀ : Cl_e1_input_d Z ω Ω κ c X B e H R j K₀ ℓ θ γ C π) (wf : WellFounded M.mem) :
    Cl_e1_club_d Ω C γ π := by
  let a : Fin 16 → M.Domain := fun i => [ω,Ω,κ,c,X,B,e,H,R,j,K₀,ℓ,θ,γ,C,π].get i
  obtain_dep ⟨F,elem,all,ext,u,onto⟩ := countable_parameters_l M CM.1 a
  let N := reduct F.structure_m
  let CN := (submodel_models_l F elem CM.1 ZFC).mpr CM
  let ZN := ZFC.models_zf_l CN
  let ξ : Env N 16 := ⟨fun i => ⟨a i,all i⟩,fun _ => u 0⟩
  let ζ := submodel_env_l F ξ
  let φ := cl_e1_input_m (.bound (0 : Fin 16)) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 13) (.bound 14) (.bound 15)
  have fc : φ.FreeClosed := cl_e1_input_m_freeClosed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have tr := submodel_formula_l F elem CM.1 ext (n := 16)
  have in₁ := (cl_e1_input_sat_l ZN ξ ..).mp ((tr φ fc ξ).mpr ((cl_e1_input_sat_l Z ζ ..).mpr in₀))
  have wfN : WellFounded N.mem := InvImage.wf (fun x : N.Domain => x.val) wf
  have got := Cl_e1_input_d.countable_club_l CN in₁ wfN u onto
  let ψ := cl_e1_club_m (.bound (1 : Fin 16)) (.bound 14) (.bound 13) (.bound 15)
  exact (cl_e1_club_sat_l Z ζ ..).mp ((tr ψ (cl_e1_club_m_freeClosed _ _ _ _ rfl rfl rfl rfl) ξ).mp
    ((cl_e1_club_sat_l ZN ξ ..).mpr got))

/-- (E1) 的单实数入口。规范双射沿原 sharp 枚举选择，实际 club 由同一组参数给出。 -/
theorem cl_real_canonical_club_l {ω Ω x B S κ : M.Domain} (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (hΩ : M.IsHartogsNumber I Ω ω) (real : Fn0_d ω ω x) (single : ∀ y, M.mem y B ↔ y = x)
    (tc : Tc_d B S) (meas : Measurable_d I κ) :
    ∃ Δ K₀ j θ γ π C,
      Cr_long_d CM ω B (fun a => M.mem a Δ) ∧ Cr_sharp_at_d Z ω B κ Δ K₀ j ∧
      M.IsSetBijectionFromTo I j κ K₀ ∧ M.IsNormalOrdinalSequence I j κ ∧ Oc_club_d κ K₀ ∧
      Rd_entry_d Ω Ω j ∧ M.SuccessorOf θ Ω ∧ Rd_entry_d θ γ j ∧ M.mem Ω γ ∧
      M.IsSetBijectionFromTo I π Ω γ ∧ Oc_club_d Ω C ∧ (∀ a, M.mem a C ↔ M.mem a K₀ ∧ M.mem a Ω) ∧
      Cl_e1_club_d Ω C γ π ∧
      ∀ a, M.mem a K₀ → ∃ Y, Ja_value_d S a Y ∧ (∀ y, M.mem y a ↔ M.mem y Y ∧ M.IsOrdinal y) ∧
        ∃ ny : Nonempty {y // M.mem y Y}, (rt_model_l Y ny).Models ZFC := by
  obtain_dep ⟨Δ,K₀,j,θ,γ,π,ℓ,η,X,long,sharp,jb,normal,kclub,ΩΩ,succ,θγ,Ωγ,πb,sum,ll,θℓ,_,ℓη,_,_,win,small,_,⟨C,club,Cread⟩,levels⟩ :=
    cl_real_next_l CM hw (wf.apply ω) hΩ real single tc meas
  obtain_dep ⟨c,R,e,H,_,src,_,size,win⟩ := win
  have data : Cl_e1_input_d Z ω Ω κ c X B e H R j K₀ ℓ θ γ C π :=
    ⟨hw,hΩ.1,hΩ.2,cl_omega_below_hartogs_l K hw hΩ,jb.1.1.input_mem_of_pairMember ΩΩ,src,size,win,jb,normal,
      (fun i hi a => small i a hi),club,Cread,sum,ll,jb.1.1.input_mem_of_pairMember ℓη,θℓ,succ,θγ,πb⟩
  exact_pack ⟨Δ,K₀,j,θ,γ,π,C,long,sharp,jb,normal,kclub,ΩΩ,succ,θγ,Ωγ,πb,club,Cread,
    Cl_e1_input_d.club_l CM data wf,levels⟩

end YesMetaZFC.SetTheory.Pmax
