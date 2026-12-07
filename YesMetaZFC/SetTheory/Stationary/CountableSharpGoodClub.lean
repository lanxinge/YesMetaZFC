import YesMetaZFC.SetTheory.Stationary.CountableSharpShellContradiction
import YesMetaZFC.SetTheory.Stationary.SingleTowerSharp
import YesMetaZFC.Model.Forcing.Extension.Generic
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut

/-! # R1a 的地面有限元好壳函数 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 可数背景允许直接选择原塔滤子。地面好壳函数由坏壳非平稳性产生。 -/
theorem cr_good_club_countable_l {ω η B S L o κ P R δ Vδ χ V X c RX α₀ ρ m W d RW α U K : M.Domain}
    (u : Nat → M.Domain) (onto : Function.Surjective u)
    (hw : M.IsOmega ω) (seq : Wd_sequence_d I ω η)
    (height : M.IsSetFunctionFromTo I η ω L) (empty : ∀ x, ¬ M.mem x o) (row : Entry_d M o κ η)
    (lim : M.IsLimitOrdinal ρ) (bound : ∀ i h, Rd_entry_d i h η → M.mem h ρ)
    (below : M.mem ρ m) (meas : Measurable_d I m) (acc : Acc M.mem m) (rankm : V_d I m W)
    (κa : M.mem κ α) (αm : M.mem α m) (wa : M.mem ω α)
    (regα : M.IsRegularCardinal I α) (strα : M.IsStrongLimitCardinal I α)
    (rU : V_d I α U) (bU : M.mem B U) (sU : M.mem S U)
    (prod : Fp_product_d Z ω η B S) (rK : V_d I κ K)
    (pK : M.mem P K) (rK' : M.mem R K) (δκ : M.mem δ κ)
    (wdδ : Woodin_d I δ) (rankδ : V_d I δ Vδ) (xV : M.mem X Vδ)
    (carrier : Ct_carrier_d I ω Vδ P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d a b)
    (χδ : M.mem χ δ) (wχ : M.mem ω χ) (regχ : M.IsRegularCardinal I χ) (strχ : M.IsStrongLimitCardinal I χ)
    (rV : V_d I χ V) (sub : M.MemberSubset V X)
    (tr : M.TransitiveSet X) (src : Smem_d I c X RX) (dst : Smem_d I d W RW)
    (params : M.mem ω X ∧ M.mem χ X ∧ M.mem α₀ X) :
    let H := smdl_structure_l I (R := RX) src.1.2.1
    let F := smdl_structure_l I (R := RW) dst.1.2.1
    ∀ (_ZH : H.Models ZF) (_ZF₀ : F.Models ZF) (e : H.Domain → F.Domain), Pe_d e →
    (∀ x, M.mem x.val V → (e x).val = x.val) →
    (e ⟨ω,params.1⟩).val = ω → (e ⟨α₀,params.2.2⟩).val = α →
    ∃ A D T f, Baire_d I ω A ∧ Cr_sharp_club_d Z ω A α D ∧
      Fseq_space_d I ω X T ∧ M.IsSetFunctionFromTo I f T X ∧
      ∀ Y, Fs_closed_d I ω f Y → ¬ Cr_bad_shell_d I ω χ α₀ X D Y := by
  dsimp only
  intro ZH ZF₀ e el fixed ew ea
  have wm := meas.1.1.transitive α αm ω wa
  have χκ := (v_ordinal_l I rK).transitive δ δκ χ χδ
  have std := (std_omega_acc_iff_l (ZF.modelsKP Z) hw).mp (acc.inv wm)
  have wκ := (v_ordinal_l I rK).transitive χ χκ ω wχ
  obtain_dep ⟨_,_,_,_,regκ,strκ,_,_⟩ := seq.woodin o κ row
  obtain_dep ⟨ν,να,f,sizeK⟩ := ZFC.inaccessible_level_small_l I CM hw wa regα strα κa rK
  obtain_dep ⟨A,D,ba,sharp,towers⟩ := ct_sharp_compare_l CM hw std wdδ rankδ carrier order
    δκ rK wκ regκ strκ κa regα να ⟨f,sizeK⟩ αm meas
  obtain_dep ⟨C,bad⟩ := cr_bad_shell_set_l I Z ω χ α₀ X D
  obtain_dep ⟨T,space⟩ := ZF.fseq_space_exists_l I Z hw X
  have wd := wdδ
  obtain_dep ⟨_,_,_,_,regδ,_,_,_⟩ := wd
  obtain ⟨V₀,pow⟩ := ZF.exists_powerSet Z X
  have cV := v_subset_mem_l I rankδ (v_power_mem_l I rankδ regδ.isLimitOrdinal xV pow)
    (fun Y hy => (pow Y).mpr (((bad Y).mp hy).1.subset_l I))
  let O := ct_order_l Z carrier order
  have notstat : ¬ Cs_stationary_d I ω X T C := by
    intro stat
    have un := stat.1.union_l I Z hw
    have cP := (carrier C).mpr ⟨⟨cV,X,T,un,stat.1⟩,stat.2⟩
    obtain_dep ⟨G,g,gc⟩ := internal_generic_l O u onto cP
      (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ cP))
    let E := extension_l M Z P R P G
    let N := ft_structure_l Z order g
    obtain_dep ⟨i,ii,ifull,iv,π,pi,pf,copies,D₀,A₁,di,ba₁,cert⟩ := towers G g
    obtain_dep ⟨j,jc,_,_⟩ := check_map_l O Z g gc
    have ji : j = i := funext fun a => (gval_check_map_l O Z g gc j jc a (i a)).mp (iv a)
    have ic := ji ▸ jc
    obtain_dep ⟨Y,w,k,a,U₀,yx,we,ke,ae,ur,bw⟩ := ct_bad_shell_seed_l CM hw wdδ
      rankδ carrier order xV tr un params
      (fun y hy => (bad y).mp hy) g gc i ii ifull iv π pi pf copies di
    let ZN := ZFC.models_zf_l (ft_models_zfc_l CM hw rankδ (Ct_carrier_d.refines_l I carrier) order g)
    exact cr_shell_witness_false_l CM hw seq height empty row lim bound below meas acc rankm κa αm wa regα strα rU
      bU sU prod rK pK rK' χκ wχ regχ strχ rV sub tr src dst O ZN g gc i ii ifull ic π pi pf
      yx we ke ae ur ba₁ cert ZH ZF₀ e el fixed ⟨ω,params.1⟩ ⟨α₀,params.2.2⟩ rfl rfl ew ea bw
  obtain_dep ⟨f₀,fn₀,_⟩ := ZF.exists_constantFunction Z I (source := T) params.1
  have avoiding : ∃ f, M.IsSetFunctionFromTo I f T X ∧ ∀ Y, M.mem Y C → ¬ Fs_closed_d I ω f Y := by
    apply Classical.byContradiction
    intro no
    have all f (fn : M.IsSetFunctionFromTo I f T X) : ∃ Y, M.mem Y C ∧ Fs_closed_d I ω f Y := by
      apply Classical.byContradiction
      intro none
      exact no ⟨f,fn,fun Y yC closed => none ⟨Y,yC,closed⟩⟩
    obtain_dep ⟨Y,yC,_⟩ := all f₀ fn₀
    exact notstat ⟨⟨space,fun Y hy => ((bad Y).mp hy).1.subset_l I,⟨Y,yC⟩,all⟩,
      fun Y hy => ((bad Y).mp hy).2.1⟩
  obtain_dep ⟨f,fn,avoid⟩ := avoiding
  exact_pack ⟨A,D,T,f,ba,sharp,space,fn,fun Y closed b => avoid Y ((bad Y).mpr b) closed⟩

end YesMetaZFC.SetTheory.Stationary
