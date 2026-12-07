import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportSeedTrace
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSeedCollapse

/-! # 同一原项图的序数后继是实际正规超幂 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 后继传递模型和原过渡的同一正规超幂实现。 -/
noncomputable def Nm_normal_step_d (ω Y K Y' d' k κ₀ U₀ a : M.Domain) : Prop :=
  Ed_filter_d I k a κ₀ U₀ ∧ ∃ κ', Rd_entry_d κ₀ κ' k ∧ M.mem a κ' ∧
  ∃ F c b C T s, (∀ f, M.mem f F ↔ M.mem f Y ∧ Fn0_d κ₀ Y f) ∧ Rp_model_d I κ₀ Y U₀ K c F b C T ∧
    Wc_iso_d C T Y' s ∧ Wf_rel_d C T ∧ Smap_d I ω c d' C Y' s ∧
    (∀ B y, Rd_entry_d B y s ↔ M.mem B C ∧ ∃ f, Rd_entry_d f B b ∧ Ee_value_d k a f y) ∧
    ∀ x y, Rd_entry_d x y k ↔ M.mem x Y ∧ ∃ f B, M.mem f F ∧ Rs_const_d κ₀ x f ∧
      Rd_entry_d f B b ∧ Rd_entry_d B y s

/-- 任意序数后继的整模型是旧阶段自身的正规超幂坍塌。
空支撑读取测度，末支撑读取求值种子，常值及原项过渡给出同一张图。 -/
theorem nm_stage_iterate_l (hZFC : M.Models ZFC)
    {ω κ θ X c R S G U α β D q j Y d K p l Y' d' K' : M.Domain}
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (oa : M.IsOrdinal α) (succ : M.SuccessorOf β α)
    (reg : M.IsRegularCardinal I θ) (rank : V_d I θ X) (κX : M.mem κ X) (uX : M.mem U X)
    (measure : Nm_measure_d κ U) (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (src : Smem_d I c X R) (diag : ∀ x y, Rd_entry_d x y D ↔ M.mem x X ∧ x = y)
    (old : Nm_stage_d Z ω α U G D q j Y d K) (new : Nm_stage_d Z ω β U G D p l Y' d' K') :
    ∃ (k t κ₀ r a J : M.Domain) (m : Smem_d I d Y K)
      (κ₁ U₁ : (smdl_structure_l I (R := K) m.1.2.1).Domain) (κ' : M.Domain),
      Nm_stage_seed_d Z ω κ α β S G q j Y d p l Y' d' k t κ₀ r a ∧
      Smap_d I ω c d X Y J ∧ Sc_theory_d I ω Y K ∧ κ₁.val = κ₀ ∧
      Rd_entry_d κ κ₀ J ∧ Rd_entry_d U U₁.val J ∧ Nm_measure_d κ₁ U₁ ∧
      Rd_entry_d κ₀ κ' k ∧ M.mem a κ' ∧ Nm_normal_step_d Z ω Y K Y' d' k κ₀ U₁.val a ∧
      ∀ x t y, M.mem x X → Nm_term_d Z ω α G t → Nm_ground_term_d S x t →
        (Rd_entry_d x y J ↔ Nm_stage_value_d q j t y) := by
  obtain_dep ⟨k,t,κ₀,r,a,seed,generate⟩ := nm_stage_successor_generate_l Z hZFC hw hκ wκ oa succ
    reg rank κX measure space funs src diag old new
  obtain_dep ⟨J,m,κ₁,U₁,κ',Jm,theory,ek,kk,uu,native,base,trace,kκ,ak,ground⟩ :=
    nm_stage_seed_filter_l Z hZFC hw hκ wκ oa succ reg rank κX uX measure space funs src diag old new seed
  have ⟨_,_,_,_,_,_,_,_,_,_,_,_,ty,_,_,_⟩ := old
  have ⟨_,_,_,_,_,_,_,_,_,_,_,_,ty',my',_,_⟩ := new
  obtain_dep ⟨F,c₀,b,C,T,s,fam,model,iso,wf,elem,graph,commute⟩ :=
    nm_seed_collapse_l Z hw ty ty' m my' theory seed.elementary kκ ak base trace generate
  refine_pack ⟨k,t,κ₀,r,a,J,m,κ₁,U₁,κ',seed,Jm,theory,ek,kk,uu,native,kκ,ak,
    ⟨trace,κ',kκ,ak,F,c₀,b,C,T,s,fam,model,iso,wf,elem,graph,?_⟩,ground⟩
  intro x y
  refine ⟨?_,fun ⟨_,f,B,_,cf,fb,by₀⟩ => commute x f B y cf fb by₀⟩
  intro xy
  have hx := seed.elementary.1.1.input_mem_of_pairMember xy
  have hκ₀ := seed.elementary.1.1.input_mem_of_pairMember kκ
  obtain_dep ⟨f,A,hf,hA,ff,fs⟩ := sc_constant_l Z hw ty m theory hκ₀ hx
  have cf : Rs_const_d κ₀ x f := fun v hv => (fs v x).mpr ⟨hv,rfl⟩
  have hF := (fam f).mpr ⟨hf,ff.mono_target_l (ty A hA)⟩
  obtain_dep ⟨B,hB,fb⟩ := model.map.projection.2.2 f hF
  obtain_dep ⟨v,_,Bv⟩ := iso.function.2.1 B hB
  exact_pack ⟨hx,f,B,hF,cf,fb,seed.elementary.1.1.1.2 x v y (commute x f B v cf fb Bv) xy ▸ Bv⟩

end YesMetaZFC.SetTheory.LargeCardinal
