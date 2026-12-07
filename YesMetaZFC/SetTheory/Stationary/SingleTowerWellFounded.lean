import YesMetaZFC.SetTheory.Stationary.SingleTowerNames
import YesMetaZFC.SetTheory.Stationary.FullExtensionCorrespondence

section _merged_0_SingleTowerEvaluation
/-! # 同一低秩种子对原始商代表的实际求值 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

noncomputable def Ct_fetch_d (s f x : M.Domain) : Prop := ∃ a u t,
  (∀ i, M.mem i a ↔ ∃ y, Rd_entry_d i y f) ∧ M.IsUnionOf u a ∧ Sp_inter_d u s t ∧ Rd_entry_d t x f

section
variable (z : M.Models ZF)

set_predicate existing Ct_fetch_d / ct_fetch_m (s f x) in M using z, z.1, (kp_pair_l (ZF.modelsKP z)) :=
  ⟪∃ a u t,
    Formula.satisfies_isDomain_iff(a, f) ∧ Formula.satisfies_isUnion_iff(u, a) ∧
    Sp_inter_d(u, s, t) ∧ rd_entry0_sat_l(t, x, f)⟫

end

/-- 固定种子和函数图后，交迹求值唯一。 -/
theorem Ct_fetch_d.unique_l (z : M.Models ZF) {s f x y : M.Domain}
    (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP z)) f) (hx : Ct_fetch_d s f x) (hy : Ct_fetch_d s f y) : x = y := by
  obtain_dep ⟨a,u,t,dom,union,cap,tx⟩ := hx
  obtain_dep ⟨b,v,w,dom',union',cap',wy⟩ := hy
  have ab := z.1.eq_of_same_members a b (fun i => (dom i).trans (dom' i).symm)
  subst b
  obtain rfl := union.eq z.1 union'
  obtain rfl := cap.unique_l z.1 cap'
  exact fn.2 t x y tx wy

variable (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))

/-- 原始商内，用同一个 (J``K) 和函数图的常值像读取该代表的实际商值。
    只要求代表的定义域条件低于 K，值域可以远高于塔高。 -/
theorem ct_seed_fetch_l {ω δ V P R κ K : M.Domain} (hw : M.IsOmega ω)
    (rank : V_d I δ V) (carrier : Ct_carrier_d I ω V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d a b)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G) (s : Ft_rep_m I G) (seed : Ft_seed_d I K s)
    (rankK : V_d I κ K) (r : Ft_rep_m I G) (low : M.mem r.condition K) :
    let N := ft_structure_l Z order generic
    let ZN := ZFC.models_zf_l (ft_models_zfc_l zC hw rank (Ct_carrier_d.refines_l I carrier) order generic)
    ∀ f : N.Domain, Ft_image_d Z order generic r.graph f →
      N.IsSetFunction (kp_pair_l (ZF.modelsKP ZN)) f ∧
      Ct_fetch_d (M := N) (ft_class_l Z order generic s) f (ft_class_l Z order generic r) := by
  let A := Ct_carrier_d.refines_l I carrier
  let N := ft_structure_l Z order generic
  let ZN := ZFC.models_zf_l (ft_models_zfc_l zC hw rank A order generic)
  let J := kp_pair_l (ZF.modelsKP ZN)
  dsimp only
  intro f fi
  obtain_dep ⟨a,ia⟩ := ft_image_total_l Z order generic r.condition
  obtain_dep ⟨U,iU⟩ := ft_image_total_l Z order generic r.support
  let σ : Env M 3 := ⟨Fin.cases r.graph (Fin.cases r.condition (fun _ => r.support)),fun _ => ω⟩
  let ρ : Env N 3 := ⟨Fin.cases f (Fin.cases a (fun _ => U)),fun _ => f⟩
  let ψ : Formula 1 3 := .conj (Formula.isFunction kpair_convention_l (.bound 0))
    (.conj (Formula.isDomain kpair_convention_l (.bound 1) (.bound 0)) (Formula.isUnion (.bound 2) (.bound 1)))
  have closed : ψ.FreeClosed := by simp -implicitDefEqProofs [ψ,Definitional.Formula.FreeClosed]
  have ground : Formula.satisfies σ ψ := by
    simp only [ψ,Formula.satisfies_conj_iff,Formula.satisfies_isFunction_iff I Z.1,
      Formula.satisfies_isDomain_iff I,Formula.satisfies_isUnion_iff]
    exact ⟨r.function,r.domain,r.union⟩
  have move := (ft_project_elementary_l zC hw rank A order generic ψ closed σ ρ
    (Fin.cases fi (Fin.cases ia (fun _ => iU)))).mpr ground
  have spec : N.IsSetFunction J f ∧ (∀ i, N.mem i a ↔ ∃ y, Rd_entry_d i y f) ∧ N.IsUnionOf U a := by
    simp only [ψ,Formula.satisfies_conj_iff,Formula.satisfies_isFunction_iff J ZN.1,
      Formula.satisfies_isDomain_iff J,Formula.satisfies_isUnion_iff] at move
    exact move
  obtain_dep ⟨t,rt,_,tr⟩ := ft_seed_rep_l I Z r.generic r.union (fun _ h => h)
  have S_K : M.MemberSubset r.support K := (v_transitive_l I rankK) r.support (ft_support_rank_l I Z rankK low r.union)
  have ne p (gp : G p) : ∃ q, M.mem q p := by
    obtain_dep ⟨_,_,_,_,h⟩ := A.valid p (generic.proper p gp).1
    exact h.2.2.1
  have intersection : Sp_inter_d (M := N) U (ft_class_l Z order generic s) (ft_class_l Z order generic t) := by
    intro q
    have exactS := ft_seed_refine_exact_l zC hw rank order generic A seed q
    have exactT := ft_seed_refine_exact_l zC hw rank order generic A tr q
    constructor
    · intro h
      obtain_dep ⟨x,hx,ix⟩ := exactT.mp h
      exact ⟨exactS.mpr ⟨x,S_K x hx,ix⟩,(ft_image_member_l Z order generic ne ix iU).mpr hx⟩
    · rintro ⟨hs,hU⟩
      obtain_dep ⟨x,_,ix⟩ := exactS.mp hs
      exact exactT.mpr ⟨x,(ft_image_member_l Z order generic ne ix iU).mp hU,ix⟩
  obtain_dep ⟨p,pr,constant⟩ := ft_const_on_rep_l Z r.generic r.union r.graph
  have pf := (ft_image_eq_l Z order generic ne (show Ft_image_d Z order generic r.graph _ from ⟨p,constant,rfl⟩) fi).mpr rfl
  let φ := rd_entry0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
  let e : Env N 3 := ⟨Fin.cases (ft_class_l Z order generic t) (Fin.cases (ft_class_l Z order generic r)
    (fun _ => ft_class_l Z order generic p)),fun _ => f⟩
  let v : Fin 3 → Ft_rep_m I G := Fin.cases t (Fin.cases r (fun _ => p))
  have bt : Ft_le_d r.condition t.condition := rt.symm ▸ ft_le_refl_l r.union
  have bp : Ft_le_d r.condition p.condition := pr.symm ▸ ft_le_refl_l r.union
  have holds : Ft_holds_d Z (source_core_l φ) v ω := by
    refine ⟨r.condition,r.generic,Fin.cases bt (Fin.cases (ft_le_refl_l r.union) (fun _ => bp)),fun q hq => ?_⟩
    obtain_dep ⟨x,qx⟩ := (r.domain q).mp hq
    have trace : Sp_inter_d r.support q q := fun x => ⟨fun h => ⟨h,(r.union x).mpr ⟨q,hq,h⟩⟩,And.left⟩
    let w : Fin 3 → M.Domain := Fin.cases q (Fin.cases x (fun _ => r.graph))
    refine ⟨w,Fin.cases ((tr.eval_l I Z.1 bt hq q).mpr trace)
      (Fin.cases ((r.eval_at_l I Z.1 hq).mpr qx) (fun _ => constant.eval_l Z bp hq)),?_⟩
    exact (source_core_sat_l φ _).mpr ((rd_entry0_sat_l Z.1 _ (.bound 0) (.bound 1) (.bound 2)).mpr qx)
  have sat := (ft_los_l zC hw rank A order generic _
    (source_core_closed_l φ (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl)) v e
      (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) ω).mpr holds
  have edge := (rd_entry0_sat_l ZN.1 e (.bound 0) (.bound 1) (.bound 2)).mp ((source_core_sat_l φ e).mp sat)
  exact_pack ⟨spec.1,a,U,ft_class_l Z order generic t,spec.2.1,spec.2.2,intersection,pf ▸ edge⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_0_SingleTowerEvaluation

section _merged_1_SingleTowerWellFounded
/-! # 原塔扩张内的全部有界代表商良基 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))

/-- 假定有实际下降列，先在原扩张中选择代表图。全部定义域条件有同一地面秩界，
    故一个低秩像种子足以在原始商里逐项重建整条下降列，违反原始商的 Foundation。 -/
theorem ct_quotient_wf_l {ω δ V P R W : M.Domain} (hw : M.IsOmega ω)
    (woodin : Woodin_d I δ) (rank : V_d I δ V) (carrier : Ct_carrier_d I ω V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d a b)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G)
    (e : M.Domain → (extension_l M Z P R P G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z P R P G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M P R P G a (e a))
    {A q C L : (extension_l M Z P R P G).Domain}
    (quot : Fe_quotient_d Z (G := G) e W A q C L) : Wf_rel_d C L := by
  let E := extension_l M Z P R P G
  let O := ct_order_l Z carrier order
  let CE := preserves_zfc_l O zC generic
  let ZE := ZFC.models_zf_l CE
  let J := kp_pair_l (ZF.modelsKP ZE)
  have ωE := image_omega_l (hEN := ZE.1) e ei ef Z (internal_foundation_l O Z generic) hw
    (fun T => KP.difference_exists_d (ZF.modelsKP ZE) T (e ω))
  apply wf_of_no_desc_l ZE (ZFC.dc_l J CE ωE)
  intro f ff desc
  let ρ : Env E 2 := ⟨Fin.cases f (fun _ => q),fun _ => q⟩
  let φ : BinarySchema 2 := { code := closedₛ set[4] ⟪∃ b,
    ⌜rd_entry0_m⌝ₚ(⌜(.bound 1 : Term 4)⌝ₛ,b,⌜(.bound 2 : Term 4)⌝ₛ) ∧
    ⌜rd_entry0_m⌝ₚ(⌜(.newest : Term 4)⌝ₛ,b,⌜(.bound 3 : Term 4)⌝ₛ)⟫ }
  have sat i k : φ.denote ρ i k ↔ ∃ b, Rd_entry_d i b f ∧ Rd_entry_d k b q := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l ZE.1,
      Definitional.Term.eval_weaken]
    rfl
  obtain_dep ⟨g,fg,chosen⟩ := ZFC.uniformize_formula_l J CE φ ρ (X := e ω) (Y := A) (by
    intro i hi
    obtain_dep ⟨b,hb,ib⟩ := ff.2.1 i hi
    obtain_dep ⟨k,kb⟩ := (quot.range b).mp hb
    exact ⟨k,(quot.function.bound_l kb).1,(sat i k).mpr ⟨b,ib,kb⟩⟩)
  have fgW : E.IsSetFunctionFromTo J g (e ω) (e W) := fg.mono_target_l J (fun x hx => by
    obtain ⟨r,hr,rfl⟩ := (quot.representatives x).mp hx
    exact (image_member_l e ei ef).mpr hr.1)
  have dom (r : Ft_rep_m I G) : E.IsDomainOf J (e r.condition) (e r.graph) := by
    intro x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := (ef r.condition x).mp hx
      obtain_dep ⟨y,ay⟩ := (r.domain a).mp ha
      exact ⟨e y,(image_entries_l e ef r.function.1 _ _).mpr ⟨a,y,ay,rfl,rfl⟩⟩
    · rintro ⟨y,xy⟩
      obtain_dep ⟨a,b,ab,rfl,_⟩ := (image_entries_l e ef r.function.1 _ _).mp xy
      exact (image_member_l e ei ef).mpr ((r.domain a).mpr ⟨b,ab⟩)
  let η : Env E 1 := ⟨fun _ => g,fun _ => g⟩
  let ψ : BinarySchema 1 := {
    code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
      (Formula.isDomain kpair_convention_l (.bound 1) .newest)) }
  have read i a : ψ.denote η i a ↔ ∃ k, Rd_entry_d i k g ∧ E.IsDomainOf J a k := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l ZE.1,
      Formula.satisfies_isDomain_iff J]
    rfl
  obtain_dep ⟨d,fd,domains⟩ := ZFC.uniformize_formula_l J CE ψ η (X := e ω) (Y := e P) (by
    intro i hi
    obtain_dep ⟨k,hk,ik⟩ := fg.2.2 i hi
    obtain ⟨r,hr,rfl⟩ := (quot.representatives k).mp hk
    exact ⟨e r.condition,(image_member_l e ei ef).mpr (generic.proper _ r.generic).1,
      (read i _).mpr ⟨e r.graph,ik,dom r⟩⟩)
  obtain_dep ⟨κ,K,hκ,rK,bound⟩ := ct_named_bounded_l zC hw woodin rank carrier order generic e ei ef ground
    (fun p hp => ((carrier p).mp hp).1.1) (fn0_of_function_l (ZF.modelsKP ZE) fd)
  have wd := woodin
  obtain_dep ⟨w,_,hw',wδ,regular,_,_,_⟩ := wd
  have eq := Z.1.eq_of_same_members w ω (fun x => ⟨hw'.2 ω hw.1 x,hw.2 w hw'.1 x⟩)
  subst w
  let N := ft_structure_l Z order generic
  let refines := Ct_carrier_d.refines_l I carrier
  let ZN := ZFC.models_zf_l (ft_models_zfc_l zC hw rank refines order generic)
  let Iₙ := kp_pair_l (ZF.modelsKP ZN)
  obtain_dep ⟨s,_,seed,_,_,_,_⟩ := ct_generic_seed_l zC hw regular.isLimitOrdinal rank carrier order generic
    (ZF.v_mem_l I Z rK rank hκ)
  obtain_dep ⟨u,iu,ωN,old⟩ := ct_generic_omega_l zC hw regular.isLimitOrdinal rank carrier order generic
    (ZF.v_ordinal_mem_l I Z rank wδ)
  obtain_dep ⟨Y,iY⟩ := ft_image_total_l Z order generic W
  obtain_dep ⟨F,cols⟩ := ct_named_function_l zC hw woodin rank carrier order generic e ei ef ground
    (fn0_of_function_l (ZF.modelsKP ZE) fgW)
  have Fspec := cols u Y iu iY
  let S := ft_class_l Z order generic s
  have ne p (gp : G p) : ∃ x, M.mem x p := by
    obtain_dep ⟨_,_,_,_,stat⟩ := refines.valid p (generic.proper p gp).1
    exact stat.2.2.1
  have row (n : M.Domain) (i : N.Domain) (hn : M.mem n ω) (in₀ : Ft_image_d Z order generic n i) :
      ∃ (r : Ft_rep_m I G) (b : E.Domain) (h : N.Domain), Fe_bounded_d Z W r ∧
        Rd_entry_d (e n) b f ∧ Rd_entry_d (e r.graph) b q ∧ Rd_entry_d (M := N) i h F ∧
        N.IsSetFunction Iₙ h ∧ Ct_fetch_d (M := N) S h (ft_class_l Z order generic r) ∧
        N.mem (ft_class_l Z order generic r) Y := by
    have neω := (image_member_l e ei ef).mpr hn
    obtain_dep ⟨k,hk,nk⟩ := fg.2.2 (e n) neω
    obtain ⟨r,hr,rfl⟩ := (quot.representatives k).mp hk
    obtain_dep ⟨b,nb,kb⟩ := (sat _ _).mp (chosen _ _ nk)
    obtain_dep ⟨p,_,np⟩ := fd.2.2 (e n) neω
    obtain_dep ⟨k,nk',pdom⟩ := (read _ _).mp (domains _ _ np)
    have eq := fg.1.2 (e n) k (e r.graph) nk' nk
    subst k
    have eq := ZE.1.eq_of_same_members p (e r.condition) fun x => (pdom x).trans (dom r x).symm
    subst p
    have bounded := bound n r.condition np
    obtain_dep ⟨h,ih⟩ := ft_image_total_l Z order generic r.graph
    obtain_dep ⟨func,fetch⟩ := ct_seed_fetch_l zC hw rank carrier order generic s seed rK r bounded h ih
    obtain_dep ⟨y,iy,mem⟩ := ft_representative_member_l Z order generic r (fn0_function_l (ZF.modelsKP Z) hr.2)
    have eq := (ft_image_eq_l Z order generic ne iy iY).mpr rfl
    exact_pack ⟨r,b,h,hr,nb,kb,((Fspec.2 n r.graph i h hn hr.1 in₀ ih).mpr nk),func,fetch,eq ▸ mem⟩
  let σ : Env N 2 := ⟨Fin.cases F (fun _ => S),fun _ => S⟩
  let χ : BinarySchema 2 := { code := closedₛ set[4] ⟪∃ h,
    ⌜rd_entry0_m⌝ₚ(⌜(.bound 1 : Term 4)⌝ₛ,h,⌜(.bound 2 : Term 4)⌝ₛ) ∧
    ⌜ct_fetch_m⌝ₚ(⌜(.bound 3 : Term 4)⌝ₛ,h,⌜(.newest : Term 4)⌝ₛ)⟫ }
  have law i x : χ.denote σ i x ↔ ∃ h, Rd_entry_d (M := N) i h F ∧ Ct_fetch_d (M := N) S h x := by
    simp only [χ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l ZN.1,
      ct_fetch_sat_l ZN,Definitional.Term.eval_weaken]
    rfl
  obtain_dep ⟨g₀,fg₀,code⟩ := ZF.exists_setFunctionFromTo_of_denote ZN Iₙ χ σ (source := u) (target := Y)
    (by
      intro i hi
      obtain_dep ⟨n,hn,in₀⟩ := (old i).mp hi
      obtain_dep ⟨r,b,h,hr,nb,kb,ih,func,fetch,mem⟩ := row n i hn in₀
      exact ⟨_,(law i _).mpr ⟨h,ih,fetch⟩⟩)
    (by
      intro i hi x y hx hy
      obtain_dep ⟨n,hn,in₀⟩ := (old i).mp hi
      obtain_dep ⟨r,b,h,hr,nb,kb,ih,func,fetch,mem⟩ := row n i hn in₀
      obtain_dep ⟨h₁,e₁,v₁⟩ := (law i x).mp hx
      obtain_dep ⟨h₂,e₂,v₂⟩ := (law i y).mp hy
      have ex := (fn0_function_l (ZF.modelsKP ZN) Fspec.1).1.2 i h₁ h e₁ ih
      have ey := (fn0_function_l (ZF.modelsKP ZN) Fspec.1).1.2 i h₂ h e₂ ih
      exact Ct_fetch_d.unique_l ZN func (ex ▸ v₁) (ey ▸ v₂))
    (by
      intro i x hi hx
      obtain_dep ⟨n,hn,in₀⟩ := (old i).mp hi
      obtain_dep ⟨r,b,h,hr,nb,kb,ih,func,fetch,mem⟩ := row n i hn in₀
      obtain_dep ⟨h₁,e₁,v₁⟩ := (law i x).mp hx
      have eq := (fn0_function_l (ZF.modelsKP ZN) Fspec.1).1.2 i h₁ h e₁ ih
      exact (Ct_fetch_d.unique_l ZN func fetch (eq ▸ v₁)) ▸ mem)
  obtain_dep ⟨B,wf,mem⟩ := wf_membership_l ZN Y
  apply wf_no_desc_l ZN ωN wf (fn0_of_function_l (ZF.modelsKP ZN) fg₀)
  intro i j x y succ ix jy
  obtain_dep ⟨n,hn,in₀⟩ := (old i).mp (fg₀.input_mem_of_pairMember ix)
  obtain_dep ⟨m,hm,jm⟩ := (old j).mp (fg₀.input_mem_of_pairMember jy)
  let ξ : Env M 2 := ⟨Fin.cases m (fun _ => n),fun _ => n⟩
  let ζ : Env N 2 := ⟨Fin.cases j (fun _ => i),fun _ => i⟩
  let θ := KP.succ0_m (.bound (0 : Fin 2)) (.bound 1)
  have sm : M.SuccessorOf m n := (KP.succ0_sat_l Z.1 ξ (.bound 0) (.bound 1)).mp
    ((ft_project_elementary_l zC hw rank refines order generic θ (KP.succ0_m_freeClosed _ _ rfl rfl) ξ ζ
      (Fin.cases jm (fun _ => in₀))).mp ((KP.succ0_sat_l ZN.1 ζ (.bound 0) (.bound 1)).mpr succ))
  have se := image_successor_l (hEN := ZE.1) e ei ef Z.1 sm
  obtain_dep ⟨r,b,h,hr,nb,kb,ih,func,fetch,rb⟩ := row n i hn in₀
  obtain_dep ⟨s,b',h',hs,mb',kb',jh,func',fetch',sb'⟩ := row m j hm jm
  have ix' := (code i x).mp ix
  have jy' := (code j y).mp jy
  obtain_dep ⟨k,ik,kx⟩ := (law i x).mp ix'.2
  obtain_dep ⟨k',jk',k'y⟩ := (law j y).mp jy'.2
  have uh := (fn0_function_l (ZF.modelsKP ZN) Fspec.1).1.2 i k h ik ih
  have vh := (fn0_function_l (ZF.modelsKP ZN) Fspec.1).1.2 j k' h' jk' jh
  have ex := Ct_fetch_d.unique_l ZN func fetch (uh ▸ kx)
  have ey := Ct_fetch_d.unique_l ZN func' fetch' (vh ▸ k'y)
  have sr := (quot.membership s r b' b hs hr kb' kb).mp (desc (e n) (e m) b b' se nb mb')
  exact (mem y x).mpr ⟨fg₀.output_mem_of_pairMember jy,fg₀.output_mem_of_pairMember ix,
    ex ▸ ey ▸ (ft_class_member_l Z order generic s r).mpr sr⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_1_SingleTowerWellFounded
