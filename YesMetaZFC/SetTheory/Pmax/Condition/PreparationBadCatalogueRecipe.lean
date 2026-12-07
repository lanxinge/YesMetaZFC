import YesMetaZFC.Model.Forcing.Proper.Generic.Hull
import YesMetaZFC.Model.Forcing.Extension.Choice
import YesMetaZFC.SetTheory.CumulativeClosure
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationBadProjection
import YesMetaZFC.Model.Forcing.Truth.ClosedReading
import YesMetaZFC.Model.Forcing.Reflection.Criterion

section _merged_0_PreparationSubnamePool
/-! # 由固定载体名界定所有子集名称 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 给每个小名称加上全部条件所得的载体名，属于同一包含名称层和偏序的极限秩窗。 -/
theorem co_ng_name_rank_l {δ W B V μ : M.Domain} (rank : V_d I δ W)
    (lim : M.IsLimitOrdinal δ) (BV : M.mem B W) (VV : M.mem V W) (nμ : Ng_name_d M B V μ) :
    M.mem μ W := by
  obtain_dep ⟨U,uW,vU,bU⟩ := v_joint_bound_l I rank VV BV
  refine v_relation_mem_l I rank lim uW (fun q hq => ?_)
  obtain_dep ⟨t,p,h,_,_⟩ := (name_unfold_l M (name_ops_l M Z) B μ).mp nμ.1 q hq
  obtain_dep ⟨tV,_,pB⟩ := (nμ.2 t p).mp ⟨q,h,hq⟩
  exact ⟨t,vU t tV,p,bU p pB,h⟩

/-- 载体值的每个实际子集都可用载体名称的一个子集精确命名。 -/
theorem co_ng_subname_l {B R z V μ τ : M.Domain} (O : Cond_order_d M B R z)
    {G : M.Domain → Prop} (g : Generic_d M B R z G)
    (nμ : Ng_name_d M B V μ) {H Y : (extension_l M Z B R z G).Domain}
    (vμ : Qval_d M B R z G μ H) (vτ : Qval_d M B R z G τ Y)
    (sub : (extension_l M Z B R z G).MemberSubset Y H) :
    ∃ t, M.MemberSubset t μ ∧ Qval_d M B R z G t Y := by
  let ρ : Env M 4 := ⟨Fin.cases B (Fin.cases R (Fin.cases z (fun _ => τ))),fun _ => B⟩
  let φ : BinarySchema 4 := {
    code := closedₛ mem_force_m (.bound 2) (.bound 3) (.bound 4) .newest (.bound 1) (.bound 5) }
  have read a p : φ.denote ρ a p ↔ Mem_force_d M B R z p a τ :=
    readₛ mem_force_sat_l M Z.1 ((ρ.push a).push p) (.bound 2) (.bound 3) (.bound 4) .newest (.bound 1) (.bound 5)
  obtain_dep ⟨S,hS⟩ := ng_source_exists_l M Z B V
  obtain_dep ⟨t,nt,mem,entry⟩ := name_comp_l M Z φ ρ B S (fun a h => ((hS a).mp h).2)
  have tμ : M.MemberSubset t μ := by
    intro q hq
    obtain_dep ⟨a,p,aS,pB,h,_⟩ := (mem q).mp hq
    obtain_dep ⟨r,hr,rm⟩ := (nμ.2 a p).mpr ⟨((hS a).mp aS).1,((hS a).mp aS).2,pB⟩
    exact (kpair_unique_l M Z.1 hr h) ▸ rm
  obtain_dep ⟨U,vt⟩ := name_value_l (R := R) (z := z) (U := G) nt
  have eq : U = Y := (preserves_zf_l O Z g).1.eq_of_same_members U Y (fun x => by
    constructor
    · intro xu
      obtain_dep ⟨a,p,ap,pg,ax⟩ := (qval_mem_l O Z g vt).mp xu
      exact (qval_mem_forcing_l O Z g ax vτ).mp ⟨p,pg,(read a p).mp ((entry a p).mp ap).2.2⟩
    · intro xy
      obtain_dep ⟨a,aV,ax⟩ := (ng_value_l O Z g nμ vμ x).mp (sub x xy)
      obtain_dep ⟨p,pg,pf⟩ := (qval_mem_forcing_l O Z g ax vτ).mpr xy
      exact (qval_mem_l O Z g vt).mpr ⟨a,p,(entry a p).mpr
        ⟨(hS a).mpr ⟨aV,qval_name_l ax⟩,(g.proper p pg).1,(read a p).mpr pf⟩,pg,ax⟩)
  exact ⟨t,tμ,eq ▸ vt⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_PreparationSubnamePool

section _merged_1_PreparationBadCatalogueRecipe
/-! # 有界坏壳目录的直接名称构造 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

noncomputable def co_bad_catalog_s : UnarySchema 4 where
  code := closedₛ[co_bad_catalog_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl] co_bad_catalog_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest

/-- 检查坐标、整份壳层名称、初段行名称。 -/
noncomputable def co_bad_catalog_env_l (w k H A : M.Domain) : Env M 4 :=
  ⟨Fin.cases w (Fin.cases k (Fin.cases H (fun _ => A))),fun _ => H⟩

noncomputable def co_bad_test_m : Formula 1 5 :=
  sp_bad_hull_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)

@[simp] theorem co_bad_test_closed_l : co_bad_test_m.FreeClosed :=
  sp_bad_hull_closed_l _ _ _ _ _ rfl rfl rfl rfl rfl

noncomputable def co_bad_test_env_l (w k H A a : M.Domain) : Env M 5 :=
  ⟨Fin.cases w (Fin.cases k (Fin.cases H (Fin.cases A (fun _ => a)))),fun _ => H⟩

/-- 目录的所有带权条目均来自同一个有界子名称池，在原条件上检验坏壳公式。 -/
set_predicate Co_bad_recipe_d / co_bad_recipe_m (B R z w k μ A D) in M using (Extensional M) :=
  ⟪∀ a p, entry_sat_l(a,p,D) ↔ a ⊆ μ ∧ p ∈ B ∧
    force_closed_read_l[⟨co_bad_test_m,co_bad_test_closed_l⟩]
      (consₛ(w,consₛ(k,consₛ(μ,consₛ(A,constₛ(1,a))))), B,R,z,p,μ)⟫

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
/-- 在载体名的实际幂集上做一次加权分离。所有候选都已经是名称。 -/
theorem co_bad_recipe_exists_l {B R z w k μ A : M.Domain} (nμ : Name_d M B μ) :
    ∃ D, Name_d M B D ∧ Co_bad_recipe_d B R z w k μ A D := by
  obtain_dep ⟨S,hS⟩ := ZF.exists_powerSet Z μ
  let ρ : Env M 7 := ⟨fun i => [B,R,z,w,k,μ,A].get i,fun _ => μ⟩
  let vs : Fin 5 → Term 9 :=
    Fin.cases (.bound 5) (Fin.cases (.bound 6) (Fin.cases (.bound 7) (Fin.cases (.bound 8) (fun _ => .bound 1))))
  let φ : BinarySchema 7 := {
    code := closedₛ[force_at_closed_l _ _ _ _ _ _ co_bad_test_closed_l
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))) rfl rfl rfl rfl] force_at_m co_bad_test_m vs (.bound 2) (.bound 3) (.bound 4) .newest }
  have read a p : φ.denote ρ a p ↔
      Forces_d M B R z co_bad_test_m (co_bad_test_env_l w k μ A a) p := by
    apply (BinarySchema.read_open _ _ ρ a p).trans
    exact (force_at_sat_l co_bad_test_m ((ρ.push a).push p) vs (.bound 2) (.bound 3) (.bound 4) .newest).trans
      (forces_env_l (B := B) (R := R) (z := z) Z.1 co_bad_test_m co_bad_test_closed_l
        ⟨fun i => (vs i).eval ((ρ.push a).push p),fun _ => μ⟩
        (co_bad_test_env_l w k μ A a)
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))) p)
  obtain_dep ⟨D,nD,_,edges⟩ := name_comp_l M Z φ ρ B S (fun a ha =>
    name_subset_l M (KP.exists_pair (ZF.modelsKP Z)) (KP.exists_union (ZF.modelsKP Z)) nμ ((hS a).mp ha))
  refine ⟨D,nD,fun a p => (edges a p).trans (and_congr (hS a) (and_congr_right fun _ => ?_))⟩
  let ξ : Env M 5 := ⟨Surface.sp_cons w (Surface.sp_cons k (Surface.sp_cons μ
    (Surface.sp_cons A (fun _ => a)))),fun _ => μ⟩
  exact (read a p).trans (forces_env_l (B := B) (R := R) (z := z) Z.1 co_bad_test_m co_bad_test_closed_l
    (co_bad_test_env_l w k μ A a) ξ (fun _ => rfl) p)

/-- 实际目录名的秩由载体名和条件集控制，需要的只是一处极限秩窗。 -/
theorem co_bad_recipe_rank_l {γ W B R z w k μ A D : M.Domain}
    (rank : V_d I γ W) (lim : M.IsLimitOrdinal γ) (BW : M.mem B W) (μW : M.mem μ W)
    (nD : Name_d M B D) (recipe : Co_bad_recipe_d B R z w k μ A D) : M.mem D W := by
  obtain_dep ⟨S,power⟩ := ZF.exists_powerSet Z μ
  have SW := v_power_mem_l I rank lim μW power
  obtain_dep ⟨U,uW,sU,bU⟩ := v_joint_bound_l I rank SW BW
  refine v_relation_mem_l I rank lim uW (fun q qD => ?_)
  obtain_dep ⟨a,p,h,_,_⟩ := (name_unfold_l M (name_ops_l M Z) B D).mp nD q qD
  obtain_dep ⟨aμ,pB,_⟩ := (recipe a p).mp ⟨q,h,qD⟩
  exact ⟨a,sU a ((power a).mpr aμ),p,bU p pB,h⟩

/-- 从柱条件与原名字逐点读回目录。在反向用载体名的子集命名实际坏壳。 -/
theorem co_bad_recipe_value_l {B R z w k μ A D V : M.Domain}
    (O : Cond_order_d M B R z) {G : M.Domain → Prop} (g : Generic_d M B R z G)
    (nμ : Ng_name_d M B V μ) (recipe : Co_bad_recipe_d B R z w k μ A D)
    {ω κ H X Y : (extension_l M Z B R z G).Domain}
    (vw : Qval_d M B R z G w ω) (vk : Qval_d M B R z G k κ)
    (vμ : Qval_d M B R z G μ H) (vA : Qval_d M B R z G A X) (vD : Qval_d M B R z G D Y) :
    Co_bad_catalog_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))) ω κ H X Y := by
  let E := extension_l M Z B R z G
  let ZE := preserves_zf_l O Z g
  let IE := kp_pair_l (ZF.modelsKP ZE)
  have truth {a : M.Domain} {T : E.Domain} (va : Qval_d M B R z G a T) :
      (∃ p, G p ∧ Forces_d M B R z co_bad_test_m (co_bad_test_env_l w k μ A a) p) ↔
      Sp_bad_hull_d IE ω κ H X T := by
    let ξ : Env E 5 := co_bad_test_env_l ω κ H X T
    exact (forcing_closed_truth_l Z O g co_bad_test_m co_bad_test_closed_l (co_bad_test_env_l w k μ A a) ξ
      (Fin.cases vw (Fin.cases vk (Fin.cases vμ (Fin.cases vA (fun _ => va)))))).trans
      (sp_bad_hull_sat_l IE ZE.1 ξ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4))
  have read a p : Entry_d M a p D ↔ M.MemberSubset a μ ∧ M.mem p B ∧
      Forces_d M B R z co_bad_test_m (co_bad_test_env_l w k μ A a) p := by
    let ξ : Env M 5 := ⟨Surface.sp_cons w (Surface.sp_cons k (Surface.sp_cons μ
      (Surface.sp_cons A (fun _ => a)))),fun _ => μ⟩
    exact (recipe a p).trans (and_congr_right fun _ => and_congr_right fun _ => forces_env_l
      (B := B) (R := R) (z := z) Z.1 co_bad_test_m co_bad_test_closed_l ξ
      (co_bad_test_env_l w k μ A a) (fun _ => rfl) p)
  intro T
  constructor
  · intro h
    obtain_dep ⟨a,p,entry,pg,va⟩ := (qval_mem_l O Z g vD).mp h
    exact (truth va).mp ⟨p,pg,((read a p).mp entry).2.2⟩
  · intro h
    obtain_dep ⟨τ,_,vt⟩ := value_name_l T
    obtain_dep ⟨a,sub,va⟩ := co_ng_subname_l Z O g nμ vμ vt h.1
    obtain_dep ⟨p,pg,pf⟩ := (truth va).mpr h
    exact (qval_mem_l O Z g vD).mpr ⟨a,p,(read a p).mpr ⟨sub,(g.proper p pg).1,pf⟩,pg,va⟩

private set_predicate Co_bad_recipe_data_d / co_bad_recipe_data_m
    (D w k μ A B R z V) in M using (Extensional M) :=
  ⟪ng_name_sat_l(B,V,μ) ∧ Co_bad_recipe_d(B,R,z,w,k,μ,A,D)⟫

include Z in
/-- 同一组加权条目在每个正条件上力迫目录准确性。 -/
theorem co_bad_recipe_force_l {B R z w k μ A D V p : M.Domain} (O : Cond_order_d M B R z)
    (nμ : Ng_name_d M B V μ) (recipe : Co_bad_recipe_d B R z w k μ A D)
    (names : ∀ i, Name_d M B (((co_bad_catalog_env_l w k μ A).push D).bound i))
    (pB : M.mem p B) (pn : p ≠ z) :
    Forces_d M B R z co_bad_catalog_s.code.erase ((co_bad_catalog_env_l w k μ A).push D) p := by
  let ρ := (co_bad_catalog_env_l w k μ A).push D
  let tail : Fin 5 → M.Domain := fun i => [B,R,z,p,V].get i
  let σ : Env M 10 := ⟨Fin.addCases (motive := fun _ => M.Domain) ρ.bound tail,ρ.free⟩
  let t : Fin 5 → Term 10 := fun i => .bound (i.castAdd 5)
  let φ : Formula 1 10 := co_bad_recipe_data_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 9)
  have input : Formula.satisfies σ φ := (co_bad_recipe_data_sat_l Z.1 σ
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 9)).mpr
    ⟨nμ,recipe⟩
  have n i : Name_d M B ((t i).eval σ) := by
    simpa only [t,σ,Term.eval_bound,Fin.addCases_left] using names i
  have p' := forces_of_countable_generics_l (Γ := ZF) co_bad_catalog_s.code.erase co_bad_catalog_s.code.closed φ
    (co_bad_recipe_data_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    t (.bound 5) (.bound 6) (.bound 7) (.bound 8) (fun _ => rfl) rfl rfl rfl rfl
    (fun N ZN _ _ η ord _ _ _ data U g _ ξ v => by
      obtain ⟨nμ',d⟩ := (co_bad_recipe_data_sat_l ZN.1 η
        (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 9)).mp data
      let ZE := preserves_zf_l ord ZN g
      have cat := co_bad_recipe_value_l ZN ord g nμ' d (v 1) (v 2) (v 3) (v 4) (v 0)
      simp only [co_bad_catalog_s, schema_read]
      exact (co_bad_catalog_sat_l (kp_pair_l (ZF.modelsKP ZE)) ZE.1 ξ
        (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest).mpr cat)
    Z Z σ O n pB pn input
  exact (forces_env_l (B := B) (R := R) (z := z) Z.1 co_bad_catalog_s.code.erase co_bad_catalog_s.code.closed _ ρ
    (fun i => by simp only [t,σ,Term.eval_bound,Fin.addCases_left]) p).mp p'

end YesMetaZFC.SetTheory.Pmax
end _merged_1_PreparationBadCatalogueRecipe
