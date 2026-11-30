import YesMetaZFC.SetTheory.Pmax.Closure.NativeConditionLimit

/-! # 条件内同时收集全部可数传递极限 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
private set_predicate Cl_native_cone_code_d / cl_native_cone_code_m (ω α Qs Gs ν i r) in M using K, K.1, (kp_pair_l K) :=
  ⟪∃ Q G, ∃ v : 4, rd_entry0_sat_l(i,Q,Qs) ∧ rd_entry0_sat_l(i,G,Gs) ∧
    rt_tuple_sat_l(v,r) ∧ Formula.satisfies_isTransitive_iff(v[1] ) ∧ Smem_d(v[0] ,v[1] ,v[2] ) ∧
    it_cone_kp_sat_l(ω,α,Q,G,v[0] ,v[1] ,v[2] ,v[3] ) ∧ ∃ f, co_inj0_sat_l(v[1] ,ν,f)⟫

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "W[" src "," R₀ "]" => smdl_structure_l I (R := R₀) (And.left (And.right (And.left src)))

/-- 把原递归的全部可数传递极限、完整初等腿和计数图收进同一工作条件内的一张实际表。 -/
theorem Co_pmax_condition_d.tape_limit_cones_l {ω Ω z q : M.Domain} (P : Co_pmax_condition_d Z ω Ω z q)
    {ω₀ z₀ E S F α ν : W[P.src,P.R].Domain}
    (wω : ω₀.val = ω) (zz : z₀.val = z) (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (zero : ∀ x, ¬ M.mem x z) (hΩ : M.IsHartogsNumber I Ω ω) (chain : M.IsSetFunction I E.val)
    (roots : ∀ i p, Rd_entry_d i p E.val → Nonempty (Co_pmax_condition_d Z ω Ω z p))
    (lim : W[P.src,P.R].IsLimitOrdinal α) (scale : Cl_limit_scale_d P.kpD ω₀ P.k α ν)
    (tape : W[P.src,P.R].IsRecursiveSequence (kp_pair_l P.kpD) (Cl_tape_next_d P.kpD ω₀ P.k z₀ E S) F α) :
    ∃ T Qs Gs H As L U C, Cl_stage_run_native_d P.kpD ω₀ P.k z₀ E α T Qs Gs H As L U ∧
      M.IsLimitOrdinal α.val ∧ M.mem α.val Ω ∧
      Cl_stage_run_d CM ω₀.val Ω z₀.val α.val T.val Qs.val Gs.val H.val As.val L.val E.val ∧
      (∀ i r s, Rd_entry_d i r F → ∀ (v : Fin 7 → W[P.src,P.R].Domain) (u : Fin 4 → W[P.src,P.R].Domain)
        (w : Fin 6 → W[P.src,P.R].Domain), Cl_tape_slots_d r s v u w →
        Cl_stage_prefix_d (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) T Qs Gs H As L ∧ Rd_entry_d i (u 1) U) ∧
      Cl_limit_cones_d P.kpD ω₀ α Qs Gs C ∧ Cl_limit_cones_d K ω₀.val α.val Qs.val Gs.val C.val ∧
      ∀ i r (v : Fin 4 → W[P.src,P.R].Domain), Rd_entry_d i r C → Rt_tuple_d v r →
        W[P.src,P.R].CardinalLessOrEqual (kp_pair_l P.kpD) (v 1) ν := by
  let W := W[P.src,P.R]
  let k := P.kpD
  let e : W.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I P.src P.transitive
  obtain ⟨T,Qs,Gs,H,As,L,U,run,lim',αΩ,ambient,keep,columns⟩ :=
    P.tape_limit_columns_l CM wω zz wf hw zero hΩ chain roots lim scale tape
  have eq : ω₀ = P.w := Subtype.ext (wω.trans P.omega_eq.symm)
  have wo : W.IsOmega ω₀ := eq.symm ▸ P.omega
  have ht : W.IsHartogsNumber (kp_pair_l k) P.k ω₀ := eq.symm ▸ P.height
  have limκ := co_hartogs_omega_limit_l k wo ht
  have wκ := cl_omega_below_hartogs_l k wo ht
  have wsub := ht.1.transitive ω₀ wκ
  have nw : M.IsOmega (e ω₀) := by simpa only [e,wω] using hw
  have sep : Sep_schema_d W := Co_zf_core_d.separates_l P.circle.core
  obtain ⟨B,_,power,_⟩ := P.circle.double_power
  obtain ⟨A,j,grid,pack⟩ := co_ad_nat_index_l Z k sep e ei full wo nw
  have square := (oc_grid_read_l k.1 (KP.exists_pair k)).mp grid
  obtain ⟨D,j₀,squareν,packν⟩ := scale.packing
  have view := cl_stage_run_native_view_l k run
  let φ : BinarySchema 5 := {
    code := closedₛ cl_native_cone_code_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest }
  let ρ : Env W 5 := ⟨fun i => [ω₀,α,Qs,Gs,ν].get i,fun _ => ω₀⟩
  have sat i r : φ.denote ρ i r ↔ Cl_native_cone_code_d k ω₀ α Qs Gs ν i r :=
    readₛ cl_native_cone_code_sat_l k ..
  obtain ⟨C,_,cf,read⟩ := co_branch_uniform_l k limκ P.circle.branch φ ρ ω₀ (ht.1.transitive ω₀ wκ) (by
    intro i iw
    obtain ⟨Q,iq⟩ := (view.models.2 i).mp iw
    obtain ⟨G,ig⟩ := (view.arrows.2 i).mp iw
    obtain ⟨_,_,_,_,_,_,_,_,X,_,_,D,_,_,_,col,_,_,_,_,⟨f,ff⟩,d,R,sm,cone,_⟩ := columns i Q G iq ig
    let v : Fin 4 → W.Domain := fun j => [d,X,R,D].get j
    obtain ⟨r,tag⟩ := rt_tuple_exists_l k v
    exact ⟨r,(sat i r).mpr ⟨Q,G,v,iq,ig,tag,col.transitive,sm,cone,f,(co_inj0_iff_l k).mpr ff⟩⟩)
  have fn := fn0_function_l k cf
  have rows i r Q G (ir : Rd_entry_d i r C) (iq : Rd_entry_d i Q Qs) (ig : Rd_entry_d i G Gs) :
      ∃ v : Fin 4 → W.Domain, Rt_tuple_d v r ∧ W.TransitiveSet (v 1) ∧
        Smem_d (kp_pair_l k) (v 0) (v 1) (v 2) ∧
        It_cone_d (kp_pair_l k) ω₀ α Q G (v 0) (v 1) (v 2) (v 3) ∧
        W.CardinalLessOrEqual (kp_pair_l k) (v 1) ν := by
    obtain ⟨Q₀,G₀,v,iq₀,ig₀,tag,tr,sm,cone,f,inj⟩ := (sat i r).mp (read i r ir)
    have eqQ := view.models.1.2 i Q₀ Q iq₀ iq
    have eqG := view.arrows.1.2 i G₀ G ig₀ ig
    exact ⟨v,tag,tr,sm,eqQ ▸ eqG ▸ cone,f,(co_inj0_iff_l k).mp inj⟩
  have f := cl_fn_domain_image_l K k e ei full fn.1 fn.2.1
  refine ⟨T,Qs,Gs,H,As,L,U,C,run,lim',αΩ,ambient,keep,⟨fn.1,fn.2.1,?_⟩,⟨f.1,f.2,?_⟩,?_⟩
  · intro i r Q G ir iq ig
    obtain ⟨v,tag,tr,sm,cone,_⟩ := rows i r Q G ir iq ig
    exact ⟨v,tag,tr,sm,cone⟩
  · change ∀ i r Q G, Rd_entry_d i r (e C) → Rd_entry_d i Q (e Qs) → Rd_entry_d i G (e Gs) → _
    intro i r Q G ir iq ig
    obtain ⟨i,r,ir₀,rfl,rfl⟩ := cl_image_entry_pull_l K k e ei full ir
    obtain ⟨i',Q,iq₀,eqQ,rfl⟩ := cl_image_entry_pull_l K k e ei full iq
    obtain ⟨i'',G,ig₀,eqG,rfl⟩ := cl_image_entry_pull_l K k e ei full ig
    have iq₀ : Rd_entry_d i Q Qs := ei eqQ ▸ iq₀
    have ig₀ : Rd_entry_d i G Gs := ei eqG ▸ ig₀
    obtain ⟨v,tag,tr,sm,cone,count⟩ := rows i r Q G ir₀ iq₀ ig₀
    obtain ⟨D,space⟩ := cl_indexed_space_l k squareν packν count scale.naturals scale.bound power
    have lift := cl_limit_cone_image_l Z k sep e ei full wf wo nw limκ P.circle.branch wsub
      (view.diagram i Q G iq₀ ig₀) (fun t c Y R tc ms =>
        cl_countable_space_l k square pack (cl_native_chart_count_l k view iq₀ ig₀ tc ms) wsub power) space cone
    exact ⟨fun j => e (v j),(cl_tuple_image_l K.1 k.1 e ei full).mp tag,
      image_transitive_l e full tr,image_smem_l e ei full k K sm,lift⟩
  · intro i r v ir tag
    obtain ⟨Q,G,w,_,_,tw,_,_,_,f,inj⟩ := (sat i r).mp (read i r ir)
    exact (rt_tuple_inj_l tw tag) ▸ ⟨f,(co_inj0_iff_l k).mp inj⟩

end YesMetaZFC.SetTheory.Pmax
