import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.TwinTreeOutward
import YesMetaZFC.Model.SetTheory.Reflection.ReflectedSeed
import YesMetaZFC.SetTheory.InnerModel.Relative.PayoffImage
import YesMetaZFC.SetTheory.InnerModel.Relative.TruthImage

section _merged_0_MeasuredPayoffSafe
/-! # 原真实返回秩层排除最小坏代码的一阶形式 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}}

private noncomputable def nm_payoff_slot_l (i : Fin 12) : Fin 12 :=
  [3,4,5,6,7,8,9,10,11,2,1,0].get i

/-- 固定原乘积、实数名字和初始段，量化全部最小坏代码及其检查名字。 -/
noncomputable def nm_payoff_safe_m (φ : Formula 1 4) : Formula 1 9 :=
  .forallE (.forallE (.forallE (.neg ((qs_source_m φ).rename nm_payoff_slot_l))))

theorem nm_payoff_safe_closed_l {φ : Formula 1 4} (hc : φ.FreeClosed) : (nm_payoff_safe_m φ).FreeClosed := by
  simp -implicitDefEqProofs [nm_payoff_safe_m,Definitional.Formula.FreeClosed,qs_source_closed_l hc]

noncomputable def nm_payoff_env_l (ρ : Env M 9) (q a b : M.Domain) : Env M 12 :=
  (((ρ.push q).push a).push b).reindex nm_payoff_slot_l

theorem nm_payoff_safe_sat_l (hZF : M.Models ZF) {φ : Formula 1 4} (hc : φ.FreeClosed) (ρ : Env M 9) :
    Formula.satisfies ρ (nm_payoff_safe_m φ) ↔ ∀ q a b, ¬ Qs_source_d hZF φ (nm_payoff_env_l ρ q a b) := by
  simp only [nm_payoff_safe_m,Formula.satisfies_forall_iff,Formula.satisfies_neg_iff,Formula.satisfies_rename,nm_payoff_env_l,
    qs_source_sat_l hZF hc]

variable (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在原真实秩层逐个排除顶条件见证，得到可以沿整个尾图搬运的单个公式。 -/
theorem nm_payoff_safe_rank_l {φ : Formula 1 4} (hc : φ.FreeClosed) {c X R θ α Vα : M.Domain}
    (src : Smem_d I c X R) (rank : V_d I θ X)
    (ρ : Env (smdl_structure_l I (R := R) src.1.2.1) 9)
    (hw : M.IsOmega (ρ.bound 0).val) (cert : Zc_model_d I (ρ.bound 0).val c X R)
    (hK : M.IsUncountableCardinal I (ρ.bound 0).val (ρ.bound 8).val)
    (seq : Wd_sequence_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (cert.native_l I Z hw)))) (ρ.bound 0) (ρ.bound 1))
    (hα : Woodin_d I α) (rankα : V_d I α Vα) (inside : M.mem (ρ.bound 0).val Vα)
    (bound : M.MemberSubset α (ρ.bound 8).val) :
    Formula.satisfies ρ (nm_payoff_safe_m φ) := by
  let native := ZFC.models_zf_l (cert.native_l I Z hw)
  apply (nm_payoff_safe_sat_l native hc ρ).mpr
  intro q sa sq data
  let η := nm_payoff_env_l ρ q sa sq
  let ν : Env _ 3 := ⟨fun i => [η.bound 5,η.bound 10,η.bound 11].get i,η.free⟩
  let ν' : Env _ 3 := ⟨ν.bound,fun _ => η.bound 5⟩
  have forced := (forces_env_l (B := η.bound 2) (R := η.bound 3) (z := η.bound 2)
    native.1 (dm_min_m φ) (dm_min_closed_l hc) ν ν' (fun _ => rfl) (η.bound 7)).mp data.minimum
  exact qs_no_minimum_l hZFC hc src (v_transitive_l I rank) rank (ρ.bound 0) hw cert
    (A₀ := ρ.bound 1) (P := ρ.bound 2) (V := ρ.bound 3) (W₀ := ρ.bound 4) (σ := ρ.bound 5)
    (a₀ := ρ.bound 6) (o := ρ.bound 7) (κ := ρ.bound 8) (q₀ := q) (sa := sa) (sq := sq) data.function
    data.product data.name data.binary data.empty data.alphabet hK data.a_check data.q_check forced seq hα rankα inside bound

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u
variable {N : Structure.{u}}

/-- 已搬到尾模型的同一排除句直接约束其泛型扩张里的实际派生收益。 -/
theorem nm_payoff_derived_l (native : N.Models ZF) {φ : Formula 1 4} (hc : φ.FreeClosed)
    (ρ : Env N 9) (safe : Formula.satisfies ρ (nm_payoff_safe_m φ))
    (clock : N.IsOmega (ρ.bound 0))
    (fa : N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP native)) (ρ.bound 1) (ρ.bound 0) (ρ.bound 4))
    (product : Fp_product_d native (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3))
    (name : Rp_name_d native (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 5))
    (binary : Bc_binary_d (ρ.bound 0) (ρ.bound 6)) (empty : ∀ x, ¬ N.mem x (ρ.bound 7))
    (first : Entry_d N (ρ.bound 7) (ρ.bound 8) (ρ.bound 1))
    {H : N.Domain → Prop} (generic : Generic_d N (ρ.bound 2) (ρ.bound 3) (ρ.bound 2) H)
    {Z S : (extension_l N native (ρ.bound 2) (ρ.bound 3) (ρ.bound 2) H).Domain}
    (value : Qval_d N (ρ.bound 2) (ρ.bound 3) (ρ.bound 2) H (ρ.bound 5) Z)
    (tc : Tc_d Z S) :
    let E := extension_l N native (ρ.bound 2) (ρ.bound 3) (ρ.bound 2) H
    let hE := preserves_zf_l (product.order_l native) native generic
    let D := Relative.la_model_l S (ZF.models_kpi_l hE)
    let hD := Relative.la_model_zf_l S hE tc.1
    let I := kp_pair_l (ZF.modelsKP hD)
    ∃ k : N.Domain → E.Domain, (∀ x, Gval_d N (ρ.bound 2) (ρ.bound 3) (ρ.bound 2) H x (k x)) ∧
      ∃ w b s T a : D.Domain, w.val = k (ρ.bound 0) ∧ b.val = Z ∧ s.val = S ∧ a.val = k (ρ.bound 6) ∧
        Lr_seed_d hD w b s ∧ Fseq_space_d I w w T ∧
        ∀ q A, Jp_d I φ s b a q A → Det_d I w b T A := by
  let E := extension_l N native (ρ.bound 2) (ρ.bound 3) (ρ.bound 2) H
  let hE := preserves_zf_l (product.order_l native) native generic
  let D := Relative.la_model_l (M := E) S (ZF.models_kpi_l hE)
  let hD := Relative.la_model_zf_l (M := E) S hE tc.1
  let I := kp_pair_l (ZF.modelsKP hD)
  obtain_dep ⟨k,ground,_,models⟩ := name.derived_model_l native (G := H) (Z := Z) clock fa product generic value
  obtain_dep ⟨w,b,s,ew,eb,es,seed,_⟩ := models S tc
  obtain_dep ⟨T,finite⟩ := ZF.fseq_space_exists_l I hD seed.1.1 w
  have ha := name.ground_real_l native clock fa product generic k ground value binary.1
  let a : D.Domain := ⟨k (ρ.bound 6),Relative.la_transitive_l (M := E) S (ZF.models_kpi_l hE) tc.1 b.property (eb.symm ▸ ha)⟩
  have real : D.mem a b := by
    change E.mem (k (ρ.bound 6)) b.val
    exact eb.symm ▸ ha
  refine_pack ⟨k,ground,w,b,s,T,a,ew,eb,es,rfl,seed,finite,?_⟩
  intro q A jp
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨x,min⟩ := jp_min_l hD (φ := φ) (ω := w) (S := s) (B := b) (T := T) (a := a) (c := q)
    hc ⟨A,jp,no⟩
  have bad : Dm_min_d hE φ Z (k (ρ.bound 6)) x.val :=
    ⟨S,tc,b,a,x,eb,rfl,rfl,real,w,s,T,seed.1,seed.2,finite,min⟩
  obtain_dep ⟨q₀,o,sa,sq,_,eo,ca,cq,_,forced,_⟩ := name.minimum_top_l native hc clock fa.1 product generic k ground value bad
  have eq := native.1.eq_of_same_members o (ρ.bound 7) (fun x => iff_of_false (eo x) (empty x))
  subst o
  let η := nm_payoff_env_l ρ q₀ sa sq
  let ν : Env N 3 := ⟨fun i => [η.bound 5,η.bound 10,η.bound 11].get i,fun _ => η.bound 5⟩
  let ν' : Env N 3 := ⟨ν.bound,η.free⟩
  have f := (forces_env_l (B := η.bound 2) (R := η.bound 3) (z := η.bound 2) native.1 (dm_min_m φ)
    (dm_min_closed_l hc) ν ν' (fun _ => rfl) (η.bound 7)).mp forced
  exact (nm_payoff_safe_sat_l native hc ρ).mp safe q₀ sa sq ⟨fa,product,name,binary,empty,first,ca,cq,f⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_MeasuredPayoffSafe

section _merged_1_MeasuredPayoffClose
/-! # 在越界的正规迭代末模型中识别原反例收益 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 末阶段保留的实数迹与越界高度识别原收益，实际赢策经规范编号回传。 -/
theorem nm_payoff_close_l {Ω P γ ℓ c X R H₀ : M.Domain} {y : Fin 18 → M.Domain}
    (hw : M.IsOmega Ω) (tp : M.TransitiveSet P) (owned : ∀ j, M.mem (y j) P) (ey : y 0 = Ω)
    (height : Oh_bound_d P γ) (γℓ : M.mem γ ℓ) (high : M.MemberSubset ℓ X) (ol : M.IsOrdinal ℓ)
    (seed₀ : Tc_d (y 2) (y 1)) (finite : Fseq_space_d I Ω Ω (y 3))
    (data : Jp_counter_d lr_payoff_m y) (number : Gs_number_d I Ω (y 3) (y 7))
    (no : ¬ Gs_det_d Ω (y 2) (y 3) (y 7) (y 8) (y 6))
    (model : Smem_d I c X R) (tx : M.TransitiveSet X) (cert : Zc_model_d I Ω c X R)
    (ρ : Env (smdl_structure_l I (R := R) model.1.2.1) 9)
    (ew : (ρ.bound 0).val = Ω) (ea : (ρ.bound 6).val = y 4)
    (clock : (smdl_structure_l I (R := R) model.1.2.1).IsOmega (ρ.bound 0))
    (safe : Formula.satisfies ρ (nm_payoff_safe_m lr_payoff_m))
    (fa : (smdl_structure_l I (R := R) model.1.2.1).IsSetFunctionFromTo
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (cert.native_l I Z hw)))) (ρ.bound 1) (ρ.bound 0) (ρ.bound 4))
    (product : Fp_product_d (ZFC.models_zf_l (cert.native_l I Z hw)) (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3))
    (name : Rp_name_d (ZFC.models_zf_l (cert.native_l I Z hw)) (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 5))
    (binary : Bc_binary_d (ρ.bound 0) (ρ.bound 6))
    (empty : ∀ x, ¬ (smdl_structure_l I (R := R) model.1.2.1).mem x (ρ.bound 7))
    (first : Entry_d (smdl_structure_l I (R := R) model.1.2.1) (ρ.bound 7) (ρ.bound 8) (ρ.bound 1))
    (generic : Gset_d (ρ.bound 2).val (ρ.bound 3).val (ρ.bound 2).val X H₀)
    (same : ∀ r, Rp_bg_d Z model (ZFC.models_zf_l (cert.native_l I Z hw))
      (ρ.bound 0) (ρ.bound 1) (ρ.bound 3) H₀ r ↔ M.mem r (y 2)) : False := by
  let N := smdl_structure_l I (R := R) model.1.2.1
  let native := ZFC.models_zf_l (cert.native_l I Z hw)
  let w := ρ.bound 0
  let Q := ρ.bound 2
  let U := ρ.bound 3
  let H : N.Domain → Prop := fun p => M.mem p.val H₀
  have g : Generic_d N Q U Q H := ((model.generic_code_l I Z.1 tx (ZF.modelsKP native) Q U Q H₀).mp generic).2
  let E := extension_l N native Q U Q H
  have hE := preserves_zf_l (product.order_l native) native g
  obtain_dep ⟨B,value,members⟩ := name.value_l native clock fa product g
  obtain_dep ⟨S,tc⟩ := ZF.tc_exists_l (kp_pair_l (ZF.modelsKP hE)) hE B
  let D := la_model_l S (ZF.models_kpi_l hE)
  have hD := la_model_zf_l S hE tc.1
  obtain_dep ⟨k,ground,w',b,s,T,a,ww,bb,ss,aa,seed,finite',determined⟩ :=
    nm_payoff_derived_l native lr_payoff_closed_l ρ safe clock fa product name binary empty first g value tc
  obtain_dep ⟨_,f,_,_,fi,ff,fixed,_⟩ := bg_extension_l Z model tx native (product.order_l native) generic
  have fw : f (k w) = Ω := (fixed w (k w) (ground w)).trans ew
  have realSet : f B = y 2 := Z.1.eq_of_same_members _ _ (fun r =>
    (name.background_image_l Z model tx native clock fa product generic value f fi ff fixed r).trans (same r))
  have functions t (ht : E.mem t B) : Fn0_d (k w) (k w) t :=
    ((members t).mp ht).function_l native clock fa product g k ground
  have wt : E.TransitiveSet (k w) := by
    intro u hu v hv
    apply (image_member_l f fi ff).mp
    have hu' := (image_member_l f fi ff).mpr hu
    rw [fw] at hu'
    exact fw.symm ▸ hw.transitive (ZF.modelsKP Z) (f u) hu' (f v) ((image_member_l f fi ff).mpr hv)
  have ha := name.ground_real_l native clock fa product g k ground value binary.1
  have seedImage := real_tc_image_l (ZF.modelsKP hE) Z.1 f fi ff wt functions ⟨k (ρ.bound 6),ha⟩ tc
  rw [realSet] at seedImage
  have seedEq : f S = y 1 := tc_unique_l Z.1 seedImage seed₀
  let e : D.Domain → M.Domain := fun t => f t.val
  have ei : Function.Injective e := fun _ _ eq => Subtype.ext (fi eq)
  have ef : ∀ t x, M.mem x (e t) ↔ ∃ u, D.mem u t ∧ e u = x := by
    intro t x
    constructor
    · intro hx
      obtain_dep ⟨u,hu,ux⟩ := (ff t.val x).mp hx
      exact ⟨⟨u,la_transitive_l S (ZF.models_kpi_l hE) tc.1 t.property hu⟩,hu,ux⟩
    · rintro ⟨u,hu,ux⟩
      exact (ff t.val x).mpr ⟨u.val,hu,ux⟩
  have eω : e w' = Ω := (congrArg f ww).trans fw
  have eb : e b = y 2 := (congrArg f bb).trans realSet
  have es : e s = y 1 := (congrArg f ss).trans seedEq
  have ep : e a = y 4 := (congrArg f aa).trans ((fixed (ρ.bound 6) (k (ρ.bound 6)) (ground (ρ.bound 6))).trans ea)
  have lift {α : M.Domain} (hα : M.mem α P) (oα : M.IsOrdinal α) :
      ∃ t : D.Domain, D.IsOrdinal t ∧ e t = α := by
    let u : N.Domain := ⟨α,high α (ol.transitive γ γℓ α (height.bound α hα oα))⟩
    have fu : f (k u) = α := fixed u (k u) (ground u)
    have ofu : M.IsOrdinal (f (k u)) := fu.symm ▸ oα
    let ρ : Env E 1 := ⟨fun _ => k u,fun _ => k u⟩
    have ou : E.IsOrdinal (k u) := (KP.ord0_sat_l (ZF.modelsKP hE) ρ .newest).mp
      ((delta0_image_l f fi ff (KP.ord0_delta_l .newest) ρ).mpr
        ((KP.ord0_sat_l (ZF.modelsKP Z) (image_env_l f ρ) .newest).mpr ofu))
    let t : D.Domain := ⟨k u,la_ordinal_l S (ZF.models_kpi_l hE) tc.1 ou⟩
    let η : Env D 1 := ⟨fun _ => t,fun _ => t⟩
    have ot : D.IsOrdinal t := (KP.ord0_sat_l (ZF.modelsKP hD) η .newest).mp
      ((la_model_delta_l S (ZF.models_kpi_l hE) tc.1 (KP.ord0_delta_l .newest) η).mpr
        ((KP.ord0_sat_l (ZF.modelsKP hE) (image_env_l (M := D) (N := E) Subtype.val η) .newest).mpr ou))
    exact ⟨t,ot,fu⟩
  obtain_dep ⟨square,cert₀,_,_,row,_,_⟩ := data.check
  obtain_dep ⟨p,hp,α,hα,q,hq,V,hV,pair,pc,αV,hB,hparam,hindex,define⟩ := row
  have code := ((square.codes_l Z α q (y 5)).mpr ⟨p,hp,pair,pc⟩).1
  have layer : Ja_d (y 1) α V := ⟨square.1.mem hα,(rc_value_sat_l Z.1 ..).mpr (cert₀.value_l αV)⟩
  obtain_dep ⟨α',oα,eα⟩ := lift (tp (y 11) (owned 11) α hα) (square.1.mem hα)
  obtain_dep ⟨q',oq,eq⟩ := lift (tp (y 11) (owned 11) q hq) (square.1.mem hq)
  have code' : Oc_pair_d I (e α') (e q') (y 5) := by simpa only [eα,eq] using code
  have layer' : Ja_d (e s) (e α') V := by simpa only [es,eα] using layer
  obtain_dep ⟨c',A',present,_,eA⟩ := jp_pull_l hD Z e ei ef lr_payoff_closed_l oα oq code' layer'
    (eb.symm ▸ hB) (ep.symm ▸ hparam) (eq.symm ▸ hindex) (by simpa only [eb,ep,eq] using define)
  have parity : Gs_parity_d Ω (y 8) := ey ▸ data.base.2.2
  have win := det_canonical_image_l hD Z e ei ef seed.1 finite' (eω.symm ▸ hw)
    (eω.symm ▸ finite) (eω.symm ▸ number) (eω.symm ▸ parity) (determined c' A' present)
  apply no
  simpa only [eω,eb,eA] using win

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_MeasuredPayoffClose
