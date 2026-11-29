import YesMetaZFC.SetTheory.Stationary.SingleTowerEvaluation

/-! # 原塔扩张内的全部有界代表商良基 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l zC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))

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
  let φ : BinarySchema 2 := { body := set[4] ⟪∃ b,
    ⌜rd_entry0_m⌝ₚ(⌜(.bound 1 : Term 4)⌝ₛ,b,⌜(.bound 2 : Term 4)⌝ₛ) ∧
    ⌜rd_entry0_m⌝ₚ(⌜(.newest : Term 4)⌝ₛ,b,⌜(.bound 3 : Term 4)⌝ₛ)⟫ }
  have sat i k : φ.denote ρ i k ↔ ∃ b, Rd_entry_d i b f ∧ Rd_entry_d k b q := by
    simp only [φ,BinarySchema.denote,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l ZE.1,
      Definitional.Term.eval_weaken]
    rfl
  obtain ⟨g,fg,chosen⟩ := ZFC.uniformize_formula_l J CE φ ρ (X := e ω) (Y := A) (by
    intro i hi
    obtain ⟨b,hb,ib⟩ := ff.2.1 i hi
    obtain ⟨k,kb⟩ := (quot.range b).mp hb
    exact ⟨k,(quot.function.bound_l kb).1,(sat i k).mpr ⟨b,ib,kb⟩⟩)
  have fgW : E.IsSetFunctionFromTo J g (e ω) (e W) := fg.mono_target_l J (fun x hx => by
    obtain ⟨r,hr,rfl⟩ := (quot.representatives x).mp hx
    exact (image_member_l e ei ef).mpr hr.1)
  have dom (r : Ft_rep_m I G) : E.IsDomainOf J (e r.condition) (e r.graph) := by
    intro x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := (ef r.condition x).mp hx
      obtain ⟨y,ay⟩ := (r.domain a).mp ha
      exact ⟨e y,(image_entries_l e ef r.function.1 _ _).mpr ⟨a,y,ay,rfl,rfl⟩⟩
    · rintro ⟨y,xy⟩
      obtain ⟨a,b,ab,rfl,_⟩ := (image_entries_l e ef r.function.1 _ _).mp xy
      exact (image_member_l e ei ef).mpr ((r.domain a).mpr ⟨b,ab⟩)
  let η : Env E 1 := ⟨fun _ => g,fun _ => g⟩
  let ψ : BinarySchema 1 := {
    body := .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
      (Formula.isDomain kpair_convention_l (.bound 1) .newest)) }
  have read i a : ψ.denote η i a ↔ ∃ k, Rd_entry_d i k g ∧ E.IsDomainOf J a k := by
    simp only [ψ,BinarySchema.denote,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l ZE.1,
      Formula.satisfies_isDomain_iff J]
    rfl
  obtain ⟨d,fd,domains⟩ := ZFC.uniformize_formula_l J CE ψ η (X := e ω) (Y := e P) (by
    intro i hi
    obtain ⟨k,hk,ik⟩ := fg.2.2 i hi
    obtain ⟨r,hr,rfl⟩ := (quot.representatives k).mp hk
    exact ⟨e r.condition,(image_member_l e ei ef).mpr (generic.proper _ r.generic).1,
      (read i _).mpr ⟨e r.graph,ik,dom r⟩⟩)
  obtain ⟨κ,K,hκ,rK,bound⟩ := ct_named_bounded_l zC hw woodin rank carrier order generic e ei ef ground
    (fun p hp => ((carrier p).mp hp).1.1) (fn0_of_function_l (ZF.modelsKP ZE) fd)
  have wd := woodin
  obtain ⟨w,_,hw',wδ,regular,_,_,_⟩ := wd
  have eq := Z.1.eq_of_same_members w ω (fun x => ⟨hw'.2 ω hw.1 x,hw.2 w hw'.1 x⟩)
  subst w
  let N := ft_structure_l Z order generic
  let refines := Ct_carrier_d.refines_l I carrier
  let ZN := ZFC.models_zf_l (ft_models_zfc_l zC hw rank refines order generic)
  let Iₙ := kp_pair_l (ZF.modelsKP ZN)
  obtain ⟨s,_,seed,_,_,_,_⟩ := ct_generic_seed_l zC hw regular.isLimitOrdinal rank carrier order generic
    (ZF.v_mem_l I Z rK rank hκ)
  obtain ⟨u,iu,ωN,old⟩ := ct_generic_omega_l zC hw regular.isLimitOrdinal rank carrier order generic
    (ZF.v_ordinal_mem_l I Z rank wδ)
  obtain ⟨Y,iY⟩ := ft_image_total_l Z order generic W
  obtain ⟨F,cols⟩ := ct_named_function_l zC hw woodin rank carrier order generic e ei ef ground
    (fn0_of_function_l (ZF.modelsKP ZE) fgW)
  have Fspec := cols u Y iu iY
  let S := ft_class_l Z order generic s
  have ne p (gp : G p) : ∃ x, M.mem x p := by
    obtain ⟨_,_,_,_,stat⟩ := refines.valid p (generic.proper p gp).1
    exact stat.2.2.1
  have row (n : M.Domain) (i : N.Domain) (hn : M.mem n ω) (in₀ : Ft_image_d Z order generic n i) :
      ∃ (r : Ft_rep_m I G) (b : E.Domain) (h : N.Domain), Fe_bounded_d Z W r ∧
        Rd_entry_d (e n) b f ∧ Rd_entry_d (e r.graph) b q ∧ Rd_entry_d (M := N) i h F ∧
        N.IsSetFunction Iₙ h ∧ Ct_fetch_d (M := N) S h (ft_class_l Z order generic r) ∧
        N.mem (ft_class_l Z order generic r) Y := by
    have neω := (image_member_l e ei ef).mpr hn
    obtain ⟨k,hk,nk⟩ := fg.2.2 (e n) neω
    obtain ⟨r,hr,rfl⟩ := (quot.representatives k).mp hk
    obtain ⟨b,nb,kb⟩ := (sat _ _).mp (chosen _ _ nk)
    obtain ⟨p,_,np⟩ := fd.2.2 (e n) neω
    obtain ⟨k,nk',pdom⟩ := (read _ _).mp (domains _ _ np)
    have eq := fg.1.2 (e n) k (e r.graph) nk' nk
    subst k
    have eq := ZE.1.eq_of_same_members p (e r.condition) fun x => (pdom x).trans (dom r x).symm
    subst p
    have bounded := bound n r.condition np
    obtain ⟨h,ih⟩ := ft_image_total_l Z order generic r.graph
    obtain ⟨func,fetch⟩ := ct_seed_fetch_l zC hw rank carrier order generic s seed rK r bounded h ih
    obtain ⟨y,iy,mem⟩ := ft_representative_member_l Z order generic r (fn0_function_l (ZF.modelsKP Z) hr.2)
    have eq := (ft_image_eq_l Z order generic ne iy iY).mpr rfl
    exact ⟨r,b,h,hr,nb,kb,((Fspec.2 n r.graph i h hn hr.1 in₀ ih).mpr nk),func,fetch,eq ▸ mem⟩
  let σ : Env N 2 := ⟨Fin.cases F (fun _ => S),fun _ => S⟩
  let χ : BinarySchema 2 := { body := set[4] ⟪∃ h,
    ⌜rd_entry0_m⌝ₚ(⌜(.bound 1 : Term 4)⌝ₛ,h,⌜(.bound 2 : Term 4)⌝ₛ) ∧
    ⌜ct_fetch_m⌝ₚ(⌜(.bound 3 : Term 4)⌝ₛ,h,⌜(.newest : Term 4)⌝ₛ)⟫ }
  have law i x : χ.denote σ i x ↔ ∃ h, Rd_entry_d (M := N) i h F ∧ Ct_fetch_d (M := N) S h x := by
    simp only [χ,BinarySchema.denote,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l ZN.1,
      ct_fetch_sat_l ZN,Definitional.Term.eval_weaken]
    rfl
  obtain ⟨g₀,fg₀,code⟩ := ZF.exists_setFunctionFromTo_of_denote ZN Iₙ χ σ (source := u) (target := Y)
    (by
      intro i hi
      obtain ⟨n,hn,in₀⟩ := (old i).mp hi
      obtain ⟨r,b,h,hr,nb,kb,ih,func,fetch,mem⟩ := row n i hn in₀
      exact ⟨_,(law i _).mpr ⟨h,ih,fetch⟩⟩)
    (by
      intro i hi x y hx hy
      obtain ⟨n,hn,in₀⟩ := (old i).mp hi
      obtain ⟨r,b,h,hr,nb,kb,ih,func,fetch,mem⟩ := row n i hn in₀
      obtain ⟨h₁,e₁,v₁⟩ := (law i x).mp hx
      obtain ⟨h₂,e₂,v₂⟩ := (law i y).mp hy
      have ex := (fn0_function_l (ZF.modelsKP ZN) Fspec.1).1.2 i h₁ h e₁ ih
      have ey := (fn0_function_l (ZF.modelsKP ZN) Fspec.1).1.2 i h₂ h e₂ ih
      exact Ct_fetch_d.unique_l ZN func (ex ▸ v₁) (ey ▸ v₂))
    (by
      intro i x hi hx
      obtain ⟨n,hn,in₀⟩ := (old i).mp hi
      obtain ⟨r,b,h,hr,nb,kb,ih,func,fetch,mem⟩ := row n i hn in₀
      obtain ⟨h₁,e₁,v₁⟩ := (law i x).mp hx
      have eq := (fn0_function_l (ZF.modelsKP ZN) Fspec.1).1.2 i h₁ h e₁ ih
      exact (Ct_fetch_d.unique_l ZN func fetch (eq ▸ v₁)) ▸ mem)
  obtain ⟨B,wf,mem⟩ := wf_membership_l ZN Y
  apply wf_no_desc_l ZN ωN wf (fn0_of_function_l (ZF.modelsKP ZN) fg₀)
  intro i j x y succ ix jy
  obtain ⟨n,hn,in₀⟩ := (old i).mp (fg₀.input_mem_of_pairMember ix)
  obtain ⟨m,hm,jm⟩ := (old j).mp (fg₀.input_mem_of_pairMember jy)
  let ξ : Env M 2 := ⟨Fin.cases m (fun _ => n),fun _ => n⟩
  let ζ : Env N 2 := ⟨Fin.cases j (fun _ => i),fun _ => i⟩
  let θ := KP.succ0_m (.bound (0 : Fin 2)) (.bound 1)
  have sm : M.SuccessorOf m n := (KP.succ0_sat_l Z.1 ξ (.bound 0) (.bound 1)).mp
    ((ft_project_elementary_l zC hw rank refines order generic θ (KP.succ0_m_freeClosed _ _ rfl rfl) ξ ζ
      (Fin.cases jm (fun _ => in₀))).mp ((KP.succ0_sat_l ZN.1 ζ (.bound 0) (.bound 1)).mpr succ))
  have se := image_successor_l (hEN := ZE.1) e ei ef Z.1 sm
  obtain ⟨r,b,h,hr,nb,kb,ih,func,fetch,rb⟩ := row n i hn in₀
  obtain ⟨s,b',h',hs,mb',kb',jh,func',fetch',sb'⟩ := row m j hm jm
  have ix' := (code i x).mp ix
  have jy' := (code j y).mp jy
  obtain ⟨k,ik,kx⟩ := (law i x).mp ix'.2
  obtain ⟨k',jk',k'y⟩ := (law j y).mp jy'.2
  have uh := (fn0_function_l (ZF.modelsKP ZN) Fspec.1).1.2 i k h ik ih
  have vh := (fn0_function_l (ZF.modelsKP ZN) Fspec.1).1.2 j k' h' jk' jh
  have ex := Ct_fetch_d.unique_l ZN func fetch (uh ▸ kx)
  have ey := Ct_fetch_d.unique_l ZN func' fetch' (vh ▸ k'y)
  have sr := (quot.membership s r b' b hs hr kb' kb).mp (desc (e n) (e m) b b' se nb mb')
  exact (mem y x).mpr ⟨fg₀.output_mem_of_pairMember jy,fg₀.output_mem_of_pairMember ix,
    ex ▸ ey ▸ (ft_class_member_l Z order generic s r).mpr sr⟩

end YesMetaZFC.SetTheory.Stationary
