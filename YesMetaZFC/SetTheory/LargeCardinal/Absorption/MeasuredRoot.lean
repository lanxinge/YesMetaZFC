import YesMetaZFC.Model.SetTheory.Reflection.ReflectedRankReals
import YesMetaZFC.Model.SetTheory.Reflection.ZfcTransfer
import YesMetaZFC.Model.SetTheory.Relations.RankImage
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureNormalization
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalMeasureTransitive
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinTypeStep
import YesMetaZFC.SetTheory.CumulativeRegularCover

/-! # 携带正规测度的初始壳及其吸收秩段 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

variable (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 同一次坍塌同时产生携带原测度的高层及用于吸收的完整 ZFC 秩段。
低层返回图是高层初等图的实际限制，适用于模型内部的全部公式码。 -/
theorem nm_root_l {ω κ U Y : M.Domain} (hw : M.IsOmega ω) (wκ : M.mem ω κ)
    (reg : M.IsRegularCardinal I κ) (strong : M.IsStrongLimitCardinal I κ)
    (measure : Nm_measure_d κ U) (rank : V_d I κ Y)
    {n} (v : Fin n → M.Domain) (inside : ∀ i, M.mem (v i) Y) :
    ∃ α V d S P c R π, Smem_d I d V S ∧ V_d I α V ∧ M.IsRegularCardinal I α ∧
    ∃ high : Smem_d I c P R,
      M.TransitiveSet P ∧ M.CardinalLessOrEqual I P ω ∧ Smap_d I ω c d P V π ∧ Rd_entry_d ω ω π ∧
      Sc_theory_d I ω P R ∧ Sc_collection_d I ω P R ∧ Sc_power_d P ∧
    ∃ k u : (smdl_structure_l I (R := R) high.1.2.1).Domain,
      Rd_entry_d k.val κ π ∧ Rd_entry_d u.val U π ∧ Nm_measure_d k u ∧
    ∃ a X T b W j, Smem_d I b Y W ∧ Zc_model_d I ω b Y W ∧ Smem_d I a X T ∧ Zc_model_d I ω a X T ∧
      Rd_entry_d a b π ∧ Rd_entry_d X Y π ∧ Rd_entry_d T W π ∧ M.mem X P ∧ Vr_d P k.val X ∧
      M.TransitiveSet X ∧ M.CardinalLessOrEqual I X ω ∧ Smap_d I ω a b X Y j ∧
      M.IsRestrictionOf I j π X ∧ Rd_entry_d ω ω j ∧ (∀ i, ∃ x, Rd_entry_d x (v i) j) := by
  obtain_dep ⟨b,W,low,cert⟩ := zc_inaccessible_l hZFC hw wκ reg strong rank
  let z : Fin 6 → M.Domain := fun i => [ω,κ,U,Y,b,W].get i
  let s : Fin (6+n) → M.Domain := Fin.addCases z v
  obtain_dep ⟨id,hid⟩ := ZF.exists_identityBijection Z I ω
  obtain_dep ⟨B,finite,params₀⟩ := ZF.finite_params_l I Z hw s
  obtain_dep ⟨A,union⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) ω B
  have count := ZF.countable_union_two_l I Z hw ⟨id,hid.1⟩
    (ZF.finite_countable_l I Z hw finite) union
  obtain_dep ⟨α,V,regular,_,rankV,hA⟩ := ZFC.v_regular_cover_l I hZFC hw A
  have vt := v_transitive_l I rankV
  obtain_dep ⟨d,S,mdl,bm⟩ := smdl_membership_l I Z ⟨A,hA⟩
  have top : Smem_d I d V S := ⟨mdl,bm⟩
  obtain_dep ⟨C,d₀,S₀,P,F,π,c,R,_,cover,_,_,pt,collapse,size,inverse,high,map⟩ :=
    selem_hull_collapse_l hZFC hw vt top (vt A hA) count
  have preimage a (ha : M.mem a A) : ∃ x, Rd_entry_d x a π := by
    obtain_dep ⟨x,_,ax⟩ := collapse.function.2.1 a (cover a ha)
    exact ⟨x,(inverse a x).mpr ax⟩
  obtain_dep ⟨digits,fix⟩ := mem_embedding_fixed_l Z pt map.1
    (fun _ _ _ _ xx yy => map.member_l I Z hw high top xx yy) (hw.transitive (ZF.modelsKP Z))
    (fun i hi => preimage i ((union i).mpr (.inl hi)))
  have hull : Rf_hull_d Z ω ω [] s α V d S P c R π :=
    ⟨rankV,regular.isLimitOrdinal,fun q h => (List.not_mem_nil h).elim,top,high,pt,size,map,digits,fix,
      fun i => preimage (s i) ((union (s i)).mpr (.inr ((params₀ _).mpr ⟨i,rfl⟩)))⟩
  have param (i : Fin 6) : ∃ x, Rd_entry_d x (z i) π := by
    simpa only [s,Fin.addCases_left] using hull.params (Fin.castAdd n i)
  obtain ⟨ω₀,ww⟩ := param 0
  obtain_dep ⟨k,kk⟩ := param 1
  obtain_dep ⟨u,uu⟩ := param 2
  obtain_dep ⟨X,xy⟩ := param 3
  obtain_dep ⟨a,ab⟩ := param 4
  obtain_dep ⟨T,tw⟩ := param 5
  have ww' : Rd_entry_d ω₀ ω π := ww
  have ωω : Rd_entry_d ω ω π :=
    (hull.map.fixed_preimage_l Z hw hull.transitive hull.model hull.target ww' hull.fixed) ▸ ww'
  have hω := hull.map.1.1.input_mem_of_pairMember ωω
  obtain_dep ⟨source,trans⟩ := hull.map.smem_preimage_l Z hw hull.transitive vt hull.model hull.target ab xy tw low
    (v_transitive_l I rank)
  obtain_dep ⟨j,ret,cut⟩ := hull.restrict_l Z hw hω source.1 low.1 xy tw
  have hX := hull.map.1.1.input_mem_of_pairMember xy
  have hXX := hull.transitive X hX
  obtain_dep ⟨f,hf⟩ := hull.count
  obtain_dep ⟨g,hg⟩ := ZF.exists_inclusionInjection Z I hXX
  obtain_dep ⟨e,he⟩ := ZF.exists_compositionInjection Z I hg hf
  have lowcert := cert.pull_l Z hw source.1 ret
  have wX := (hull.map.member_l I Z hw hull.model hull.target ωω xy).mpr (ZF.v_ordinal_mem_l I Z rank wκ)
  have jω := (cut.2 ω ω).mpr ⟨wX,ωω⟩
  let N := smdl_structure_l I (R := R) hull.model.1.2.1
  let k₀ : N.Domain := ⟨k,hull.map.1.1.input_mem_of_pairMember kk⟩
  let u₀ : N.Domain := ⟨u,hull.map.1.1.input_mem_of_pairMember uu⟩
  let X₀ : N.Domain := ⟨X,hX⟩
  have κV : M.mem κ V := map.1.1.output_mem_of_pairMember kk
  have UV : M.mem U V := map.1.1.output_mem_of_pairMember uu
  let nv : Nonempty {x // M.mem x V} := ⟨⟨κ,κV⟩⟩
  let mφ := nm_measure_m (.bound (1 : Fin 2)) .newest
  have mfc : mφ.FreeClosed := nm_measure_m_freeClosed _ _ rfl rfl
  let ξ : Env N 2 := ⟨Fin.cases u₀ (fun _ => k₀),fun _ => k₀⟩
  let η : Env (rt_model_l V nv) 2 := ⟨Fin.cases ⟨U,UV⟩ (fun _ => ⟨κ,κV⟩),fun _ => ⟨κ,κV⟩⟩
  have ht : Formula.satisfies η mφ := (nm_measure_sat_l (rt_model_ext_l Z.1 vt nv) η _ _).mpr
    (nm_measure_transitive_l Z.1 vt κV UV (fun x h => v_subset_mem_l I rankV κV h) measure)
  have moved := (smap_source_l I Z hw high.1 top.1 map mφ mfc ξ
    ⟨η.bound,η.free⟩ (Fin.cases uu (fun _ => kk))).mpr ((smem_formula_l I top nv mφ η).mp ht)
  have pext := smem_ext_l I high.1 high.2 pt Z.1
  have topExt := smem_ext_l I top.1 top.2 vt Z.1
  have m : Nm_measure_d k₀ u₀ := (nm_measure_sat_l pext ξ _ _).mp moved
  obtain_dep ⟨F₀,F₁,hF₀,hF₁,vrV,_⟩ := vr_source_l Z rankV regular.isLimitOrdinal
    (ZF.v_ordinal_height_l Z rankV reg.isCardinal.1 κV) rank
  have vr := (map.hierarchy_l Z hw pt vt high top kk xy).mpr
    ⟨F₀,F₁,hF₀,hF₁,fun x _ => vrV x⟩
  have sc := (sc_v_theory_l hZFC regular.isLimitOrdinal rankV ω S top).pull_l I Z hw high.1 top.1 map
  have coll := (sc_v_collection_l hZFC regular rankV ω S top).pull_l I Z hw high.1 top.1 pext topExt map
  have power := (sc_power_iff_l Z hw pt vt high top map).mpr
    (sc_v_power_l (ZF.modelsKP Z) regular.isLimitOrdinal rankV)
  have params i : ∃ x, Rd_entry_d x (v i) j := by
    obtain_dep ⟨x,hx⟩ := hull.params (Fin.natAdd 6 i)
    have e : Rd_entry_d x (v i) π := by simpa only [s,Fin.addCases_right] using hx
    exact ⟨x,(cut.2 x (v i)).mpr
      ⟨(hull.map.member_l I Z hw hull.model hull.target e xy).mpr (inside i),e⟩⟩
  exact_pack ⟨α,V,d,S,P,c,R,π,hull.target,hull.rank,regular,hull.model,hull.transitive,hull.count,hull.map,ωω,sc,coll,power,
    k₀,u₀,kk,uu,m,a,X,T,b,W,j,low,cert,source,lowcert,ab,xy,tw,hX,vr,trans,⟨e,he⟩,ret,cut,jω,params⟩

end YesMetaZFC.SetTheory.LargeCardinal
