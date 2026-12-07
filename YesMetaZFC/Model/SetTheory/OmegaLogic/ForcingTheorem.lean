import YesMetaZFC.Model.SetTheory.OmegaLogic.Preservation
import YesMetaZFC.Model.SetTheory.OmegaLogic.RankCounterexample
import YesMetaZFC.Model.SetTheory.Internal.FormulaFiniteRank
import YesMetaZFC.SetTheory.Stationary.FullInaccessibleCut
import YesMetaZFC.SetTheory.Stationary.FullSmallForcing
import YesMetaZFC.SetTheory.Stationary.FullWoodin
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinInitial

/-! # 真类个 Woodin 基数下的 Ω 力迫定理 -/
namespace YesMetaZFC.SetTheory.OmegaLogic
open Definitional.Project InnerModel Internal LargeCardinal Stationary Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

private theorem ol_list_rank_l (Z : M.Models ZF) (s : List M.Domain) :
    ∃ α X, V_d (kp_pair_l (ZF.modelsKP Z)) α X ∧ ∀ x, x ∈ s → M.mem x X := by
  let I := kp_pair_l (ZF.modelsKP Z)
  have cover (s : List M.Domain) : ∃ A, ∀ x, x ∈ s → M.mem x A := by
    induction s with
    | nil => exact (KP.exists_empty (ZF.modelsKP Z)).imp fun _ _ x hx => (List.not_mem_nil hx).elim
    | cons y s ih =>
      obtain_dep ⟨A,hA⟩ := ih
      obtain_dep ⟨B,hB⟩ := KP.exists_insert (ZF.modelsKP Z) A y
      exact ⟨B,fun x hx => (hB x).mpr (((List.mem_cons.mp hx).elim Or.inr (fun h => Or.inl (hA x h))))⟩
  obtain_dep ⟨A,hA⟩ := cover s
  obtain_dep ⟨α,X,rX,aX⟩ := ZF.v_cover_l I Z A
  exact ⟨α,X,rX,fun x hx => v_transitive_l I rX A aX x (hA x hx)⟩

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem ol_from_forces_countable_l (d : Nat → M.Domain) (onto : Function.Surjective d)
    (cof : Wd_proper_d I) {ω T a Q D z p : M.Domain} (hw : M.IsOmega ω)
    (code : ∃ n F k, Sformula_d I ω a n F k) (O : Cond_order_d M Q D z) (hp : M.mem p Q) (nz : p ≠ z)
    (forced : Ol_force_d ol_valid_body_m Q D z p ω T a) : Ol_valid_d I ω T a := by
  classical
  apply Classical.byContradiction
  intro fail
  obtain_dep ⟨B,R,v,L,H,h,b,hb,j,jc,α,oα,hT,ha⟩ := ol_invalid_generic_l Z d onto fail
  obtain_dep ⟨i,ic,ifull,inj⟩ := check_map_l L Z h hb
  have eq x : j x = i x := by
    obtain_dep ⟨t,ct,_,_⟩ := zf_check_l M Z (h.proper b hb).1 x
    exact qval_unique_l (jc x t ct) (ic x t ct)
  simp only [eq] at hT ha
  obtain_dep ⟨K,rK⟩ := ZF.v_exists_l I Z (hw.isOrdinal (ZF.modelsKP Z))
  obtain_dep ⟨S,pow⟩ := ZF.exists_powerSet Z K
  -- 原扩张的代码集就是地面代码集的规范像，故理论中的每个代码属于 Vω。
  have tK : M.MemberSubset T K := by
    let ZH := preserves_zf_l L Z h
    have hwH := image_omega_l (hEN := ZH.1) i inj ifull Z (internal_foundation_l L Z h) hw
      (fun Y => KP.difference_exists_d (ZF.modelsKP ZH) Y (i ω))
    obtain_dep ⟨F,cF⟩ := scode_exists_l I Z hw
    obtain_dep ⟨_,_,_,_,_,_,_,_,U,_,_,cU,sub,_⟩ := hT
    have eu := scode_unique_l _ ZH.1 cU (image_scode_l Z ZH i inj ifull hw hwH cF)
    intro x hx
    have xF := (image_member_l i inj ifull).mp (eu ▸ sub (i x) ((image_member_l i inj ifull).mpr hx))
    obtain_dep ⟨_,_,_,h⟩ := (cF x).mp xF
    exact sformula_finite_rank_l Z hw rK h
  obtain_dep ⟨_,_,_,aCode⟩ := code
  have aK := sformula_finite_rank_l Z hw rK aCode
  have trK := v_transitive_l I rK
  have trS : M.TransitiveSet S := fun x hx y hy => (pow y).mpr (trK y ((pow x).mp hx y hy))
  have sω := (pow ω).mpr (ZF.v_ordinal_subset_l I Z rK)
  have sT := (pow T).mpr tK
  have sa := (pow a).mpr (trK a aK)
  -- 反例在内层不可达高度 κ 处读出，外层 Woodin 高度 δ 用来构造全塔。
  obtain_dep ⟨β,Y,rY,hy⟩ := ol_list_rank_l Z [ω,T,a,α,B,R,v,Q]
  obtain_dep ⟨δ,βδ,wd⟩ := cof β (v_ordinal_l I rY)
  obtain_dep ⟨κ,βκ,κδ,ωκ,rκ,sκ⟩ := woodin_inaccessible_above_l I C hw wd βδ
  have ⟨w,_,ow,wδ,regular,strong,_,_⟩ := wd
  have wω := Z.1.eq_of_same_members w ω (fun x => ⟨ow.2 ω hw.1 x,hw.2 w ow.1 x⟩)
  have ωδ : M.mem ω δ := wω ▸ wδ
  obtain_dep ⟨X,rX⟩ := ZF.v_exists_l I Z rκ.isCardinal.1
  obtain_dep ⟨V,rV⟩ := ZF.v_exists_l I Z regular.isCardinal.1
  have below x (hx : M.mem x Y) := ZF.v_mono_l I Z rY rX (rκ.isCardinal.1.transitive.memberSubset βκ) x hx
  have large x (hx : M.mem x X) := ZF.v_mono_l I Z rX rV (regular.isCardinal.1.transitive.memberSubset κδ) x hx
  have tX := below T (hy T (by simp))
  have aX := below a (hy a (by simp))
  have bad := ol_local_counterexample_l C hw ωκ rκ sκ rX tX aX (below α (hy α (by simp)))
    (below B (hy B (by simp))) (below R (hy R (by simp))) (below v (hy v (by simp))) oα L h hb i inj ifull ic ⟨hT,ha⟩
  clear hT ha eq
  obtain_dep ⟨P,U,car,order,OP,_⟩ := ft_exists_l Z ω V
  have kv := ZF.v_mem_l I Z rK rV ωδ
  have sv := v_power_mem_l I rV regular.isLimitOrdinal kv pow
  obtain_dep ⟨c,cpick,absorb⟩ := ft_absorb_l C hw regular.isLimitOrdinal rV (ZF.v_ordinal_mem_l I Z rV ωδ) car order O
    (large Q (below Q (hy Q (by simp)))) kv (ZFC.v_omega_countable_l C hw rK)
  obtain_dep ⟨G,g,gc⟩ := internal_generic_l OP d onto cpick (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ cpick))
  obtain_dep ⟨pred,part⟩ := absorb g gc
  obtain_dep ⟨e,ei,ef,eg,W,_,_,limW,rankW,_,_,_,_,_,A,q,F,S₀,f,quot,iso⟩ := fe_woodin_p_l C hw wd rV car order g
  let E := extension_l M Z P U P G
  let CE := preserves_zfc_l OP C g
  let ZE := ZFC.models_zf_l CE
  let IE := kp_pair_l (ZF.modelsKP ZE)
  obtain_dep ⟨J,img⟩ := Classical.axiomOfChoice (ft_image_total_l Z order g)
  have Jmem {x y} : M.mem x y ↔ (ft_structure_l Z order g).mem (J x) (J y) :=
    (ft_image_member_l Z order g (fun _ => ft_generic_point_l Z car g) (img x) (img y)).symm
  have lift {x} (xV : M.mem x V) := fe_collapse_forward_l C hw ωδ regular strong rV car order g quot iso
    (img V) (Jmem.mp xV)
  have fix x (hx : M.mem x S) : Fe_collapse_d Z order g e V q f (J x) (e x) := by
    obtain_dep ⟨y,_,xy⟩ := lift (v_transitive_l I rV S sv x hx)
    have eq := fe_ground_fixed_l C hw rV car order g ZE e ei ef quot iso regular.isLimitOrdinal sv trS (img V)
      (fun z hz p im => pred z ((pow z).mp hz) p im) x (J x) y hx (img x) xy
    exact eq ▸ xy
  obtain_dep ⟨k,_,ck⟩ := lift (ZF.v_ordinal_mem_l I Z rV κδ)
  obtain_dep ⟨X',_,cX⟩ := lift (ZF.v_mem_l I Z rX rV κδ)
  have ⟨_,_,regδ,_,rδ⟩ := ft_inacc_data_l C hw rV car order g ωδ regular strong rV (img ω) (img δ) (img V)
  have ⟨_,ab,rg,st,rr⟩ := ft_inacc_data_l C hw rV car order g ωκ rκ sκ rX (img ω) (img κ) (img X)
  obtain_dep ⟨above,reg,str,rX'⟩ := fe_inaccessible_cut_l C hw ωδ regular strong rV car order g ZE quot iso
    limW rankW (img V) rδ regδ.isLimitOrdinal (fix ω sω) ck cX ab rg st rr
  have hω' := image_omega_l (hEN := ZE.1) e ei ef Z (internal_foundation_l OP Z g) hw
    (fun Y => KP.difference_exists_d (ZF.modelsKP ZE) Y (e ω))
  -- 相对化后的反例公式有界，沿塔嵌入及坍塌传输；三个句法参数由坍塌固定。
  have moved : Formula.satisfies (ol_cut_env_l X' (e ω) (e T) (e a)) ol_cut_body_m := by
    have raw := (ft_project_elementary_l C hw rV (car.refines_l _) order g ol_cut_body_m ol_cut_body_closed_l
      (ol_cut_env_l X ω T a) (ol_cut_env_l (J X) (J ω) (J T) (J a))
      (Fin.cases (img a) (Fin.cases (img T) (Fin.cases (img ω) (Fin.cases (img X) (fun i => i.elim0)))))).mpr bad
    exact (fe_collapse_delta_l C hw ωδ regular strong rV car order g quot iso (img V) (v_transitive_l _ rδ)
      ol_cut_body_m ol_cut_body_closed_l (lr_rel_delta_l ..) _ _
      (Fin.cases (fix a sa) (Fin.cases (fix T sT) (Fin.cases (fix ω sω) (Fin.cases cX (fun i => i.elim0)))))).mp raw
  obtain_dep ⟨dE,ontoE⟩ := extension_countable_l Z (B := P) (R := U) (z := P) (G := G) d onto
  have failE := ol_local_counterexample_up_l CE dE ontoE hω' above reg str rX'
    (((fix T sT).member_l Z order g quot iso cX).mp (Jmem.mp tX))
    (((fix a sa).member_l Z order g quot iso cX).mp (Jmem.mp aX)) moved
  -- 塔扩张是先取原偏序泛型再取商泛型得到的同一个扩张。
  obtain_dep ⟨H',h',ph',b',hb',j',jc',Q',D',K',O',g',comparison⟩ := part hp nz
  let Z' := preserves_zf_l O Z h'
  let Z'' := preserves_zf_l O' Z' g'
  have first := (ol_valid_sat_l (kp_pair_l (ZF.modelsKP Z')) Z'.1 _ (.bound 2) (.bound 1) .newest).mp
    ((ol_force_truth_l O Z h' hb' j' jc' ol_valid_body_m ol_valid_body_closed_l ω T a).mp ⟨p,ph',forced⟩)
  obtain_dep ⟨c',hc'⟩ := g'.inhabited
  obtain_dep ⟨k',kc',_,_⟩ := check_map_l O' Z' g' hc'
  have second := ol_valid_extension_l Z' first O' g' hc' k' kc'
  have vE : Ol_valid_d IE (e ω) (e T) (e a) := (ol_valid_sat_l IE ZE.1 _ (.bound 2) (.bound 1) .newest).mp
    ((comparison.formula_l e (k' ∘ j') eg
      (fun x => (gval_check_map_l O' Z' g' hc' k' kc' (j' x) (k' (j' x))).mpr rfl)
      (fun _ _ _ h₁ h₂ => h₁.unique_l O' Z' g' h₂) ol_valid_body_m (fun i => [a,T,ω].get i) a).mpr
      ((ol_valid_sat_l (kp_pair_l (ZF.modelsKP Z'')) Z''.1 _ (.bound 2) (.bound 1) .newest).mpr second))
  obtain_dep ⟨P₀,R₀,z₀,O₀,G₀,g₀,p₀,h₀,j₀,c₀,α₀,o₀,t₀,a₀⟩ := failE
  exact a₀ (ol_valid_generic_l ZE dE ontoE vE O₀ g₀ h₀ j₀ c₀ α₀ o₀ t₀)

private theorem ol_force_valid_sat_l (hE : Extensional M) {n} (ρ : Env M n) (B R z p ω T a : Term n) :
    Formula.satisfies ρ (ol_force_m ol_valid_body_m B R z p ω T a) ↔
      Ol_force_d ol_valid_body_m (B.eval ρ) (R.eval ρ) (z.eval ρ) (p.eval ρ) (ω.eval ρ) (T.eval ρ) (a.eval ρ) :=
  ol_force_sat_l ol_valid_body_m ol_valid_body_closed_l hE ρ B R z p ω T a

@[simp] private theorem ol_force_valid_closed_l {n} (B R z p ω T a : Term n)
    (hB : B.freeSupport = []) (hR : R.freeSupport = []) (hz : z.freeSupport = []) (hp : p.freeSupport = [])
    (hw : ω.freeSupport = []) (hT : T.freeSupport = []) (ha : a.freeSupport = []) :
    (ol_force_m ol_valid_body_m B R z p ω T a).FreeClosed := by
  apply ol_force_m_freeClosed <;> first | exact ol_valid_body_closed_l | assumption

section
variable (J : kpair_convention_l.Interpretation M)
private set_predicate Ol_force_input_d / ol_force_input_m (B R z p ω T a) in M using J :=
  ⟪Formula.satisfies_isOmega_iff(ω) ∧ (∃ n F k, sformula_sat_l(ω, a, n, F, k)) ∧
    cond_order_sat_l(B, R, z) ∧ p ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(p, z) ∧
    ol_force_valid_sat_l(B, R, z, p, ω, T, a)⟫
end

/-- 真类个 Woodin 基数下，正条件力迫的 Ω 后承已经在地模型成立。 -/
theorem ol_from_forces_l (cof : Wd_proper_d I) {ω T a B R z p : M.Domain} (hw : M.IsOmega ω)
    (code : ∃ n F k, Sformula_d I ω a n F k) (O : Cond_order_d M B R z)
    (hp : M.mem p B) (nz : p ≠ z) (forced : Ol_force_d ol_valid_body_m B R z p ω T a) : Ol_valid_d I ω T a := by
  let ρ : Env M 7 := ⟨fun i => [a,T,ω,p,z,R,B].get i,fun _ => a⟩
  obtain_dep ⟨N,ext,theory,η,transfer,d,onto⟩ := FirstOrderSemantics.countable_env_l M Z.1 ρ
  have CN := (theory ZFC).mpr C
  let J := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))
  have ax : M.Models (fun s => s = Axioms.woodin_proper) :=
    ⟨Z.1,fun _ eq => eq.symm ▸ (wd_proper_axiom_sat_l I Z.1).mpr cof⟩
  have wd := (wd_proper_axiom_sat_l J ext).mp (((theory _).mpr ax).2 _ rfl)
  have read := ol_force_input_sat_l I Z.1 ρ (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have fc : (ol_force_input_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) (.newest : Term 7)).FreeClosed :=
    ol_force_input_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl
  have tr := transfer _ fc
  obtain_dep ⟨w,c,L,m,n,f⟩ := (ol_force_input_sat_l J ext η (.bound 6) (.bound 5) (.bound 4) (.bound 3)
    (.bound 2) (.bound 1) .newest).mp (tr.mp (read.mpr ⟨hw,code,O,hp,nz,forced⟩))
  have valid := ol_from_forces_countable_l CN d onto wd w c L m n f
  exact (ol_valid_sat_l I Z.1 ρ (.bound 2) (.bound 1) .newest).mp
    ((transfer _ (ol_valid_m_freeClosed _ _ _ rfl rfl rfl)).mpr
      ((ol_valid_sat_l J ext η (.bound 2) (.bound 1) .newest).mpr valid))

/-- 真类个 Woodin 基数下，任意集合力迫扩张与地模型对同一 Ω 后承给出同一判断。 -/
theorem ol_forcing_l (cof : Wd_proper_d I) {ω T a B R z : M.Domain} (hw : M.IsOmega ω)
    (code : ∃ n F k, Sformula_d I ω a n F k) (O : Cond_order_d M B R z)
    {G} (g : Generic_d M B R z G) {b} (gb : G b)
    (j : M.Domain → (extension_l M Z B R z G).Domain)
    (jc : ∀ x t, Check_d M b x t → Qval_d M B R z G t (j x)) :
    Ol_valid_d I ω T a ↔ Ol_valid_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))) (j ω) (j T) (j a) := by
  refine ⟨fun h => ol_valid_extension_l Z h O g gb j jc,fun h => ?_⟩
  obtain_dep ⟨p,gp,force⟩ := (ol_force_truth_l O Z g gb j jc ol_valid_body_m ol_valid_body_closed_l ω T a).mpr
    ((ol_valid_sat_l _ (extension_ext_l O Z g) _ (.bound 2) (.bound 1) .newest).mpr h)
  exact ol_from_forces_l C cof hw code O (g.proper p gp).1 (g.proper p gp).2 force

end YesMetaZFC.SetTheory.OmegaLogic
