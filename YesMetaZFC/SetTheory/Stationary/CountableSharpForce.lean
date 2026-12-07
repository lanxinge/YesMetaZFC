import YesMetaZFC.SetTheory.Stationary.CountableSharpPrefix
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 消去比较用全乘积泛型的存在前提 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

section
variable (hE : Extensional M)

set_predicate Cr_top_native_d / cr_top_m (ω δ P R σ r) in M using hE, (cr_sharp_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) : Formula 1 4),
    (cr_sharp_m_freeClosed (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3) rfl rfl rfl rfl) satisfies cr_top_native_l :=
  ⟪∃ o s t u, (∀ x ∈ o, ⊥) ∧ check_sat_l(o, ω, s) ∧ check_sat_l(o, δ, t) ∧ check_sat_l(o, r, u) ∧
    force_at_anchor_sat_l(rowₛ[s, σ, t, u] , P, R, P, o, σ)⟫

end

theorem cr_top_m_closed_l {n} (ω δ P R σ r : Term n)
    (hw : ω.freeSupport = []) (hd : δ.freeSupport = []) (hp : P.freeSupport = [])
    (ht : R.freeSupport = []) (hs : σ.freeSupport = []) (hr : r.freeSupport = []) :
    (cr_top_m ω δ P R σ r).FreeClosed :=
  cr_top_m_freeClosed ω δ P R σ r hw hd hp ht hs hr

theorem cr_top_sat_l {n} (z : M.Models ZF) (ρ : Env M n) (ω δ P R σ r : Term n) :
    Formula.satisfies ρ (cr_top_m ω δ P R σ r) ↔
      Cr_top_d (ω.eval ρ) (δ.eval ρ) (P.eval ρ) (R.eval ρ) (σ.eval ρ) (r.eval ρ) := by
  simp only [cr_top_m,Cr_top_d,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_forallMem_iff,Formula.satisfies_falsum_iff,check_sat_l M z.1,force_at_sat_l,
    Definitional.Term.eval_weaken]
  refine exists_congr fun o => exists_congr fun s => exists_congr fun t => exists_congr fun u => ?_
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  apply forces_env_l z.1 _ (cr_sharp_m_freeClosed _ _ _ _ rfl rfl rfl rfl)
  exact Fin.cases rfl (Fin.cases (by
    change σ.weaken.weaken.weaken.weaken.eval ((((ρ.push o).push s).push t).push u) = σ.eval ρ
    simp only [Definitional.Term.eval_weaken])
    (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))

variable (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "ext" => YesMetaZFC.Model.Forcing.Internal.extension_l

/-- 逐码比较只需要两个原乘积真值，不需要先生成完整任务域或第二份测度证书。 -/
theorem cr_small_top_generic_l {ω η P R W o κ Q T b σ δ r : M.Domain}
    (hw : M.IsOmega ω) (fa : M.IsSetFunctionFromTo I η ω W)
    (empty : ∀ x, ¬ M.mem x o) (row : Entry_d M o κ η)
    (card : M.IsUncountableCardinal I ω κ) (size : M.CardinalLessOrEqual I Q κ)
    (p : Fp_product_d Z ω η P R) (name : Rp_name_d Z ω η P σ)
    (O : Cond_order_d M Q T Q) (top : ∀ q, M.mem q Q → Entry_d M q b T)
    {S : M.Domain → Prop} (g : Generic_d M Q T Q S) (hb : S b)
    (i : M.Domain → (ext M Z Q T Q S).Domain) (ii : Function.Injective i)
    (ifull : ∀ a x, (ext M Z Q T Q S).mem x (i a) ↔ ∃ y, M.mem y a ∧ i y = x)
    (checks : ∀ a t, Check_d M b a t → Qval_d M Q T Q S t (i a))
    {K : (ext M Z Q T Q S).Domain → Prop}
    (k : Generic_d (ext M Z Q T Q S) (i P) (i R) (i P) K)
    {σ' : (ext M Z Q T Q S).Domain}
    (name' : Rp_name_d (preserves_zf_l O Z g) (i ω) (i η) (i P) σ') :
    Cr_top_d ω δ P R σ r ↔ Cr_top_d (i ω) (i δ) (i P) (i R) σ' (i r) := by
  let E := ext M Z Q T Q S
  let ZE := preserves_zf_l O Z g
  have hw' := image_omega_l (hEN := ZE.1) i ii ifull Z (internal_foundation_l O Z g) hw
    (fun t => KP.difference_exists_d (ZF.modelsKP ZE) t (i ω))
  have fa' : E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZE)) (i η) (i ω) (i W) := image_function_l i ii ifull fa
  have p' := p.ground_image_l Z ZE i ii ifull hw hw' fa
  obtain_dep ⟨o',empty',ho'⟩ := hw.1.1
  have ho : M.mem o ω := (Z.1.eq_of_same_members o' o fun x => iff_of_false (empty' x) (empty x)) ▸ ho'
  obtain_dep ⟨one,succ,h₁⟩ := hw.1.2 o ho
  obtain_dep ⟨G,h,f,fi,fo,ff,fg,real⟩ :=
    cr_small_common_l zC hw ho empty h₁ succ fa row card size p O top g hb i ii ifull checks k
  let OP := p.order_l Z
  let OY := p'.order_l ZE
  obtain_dep ⟨a,ha⟩ := h.inhabited
  obtain_dep ⟨d,hd⟩ := k.inhabited
  obtain_dep ⟨l,lc,_,_⟩ := check_map_l OP Z h ha
  obtain_dep ⟨l',lc',_,_⟩ := check_map_l OY ZE k hd
  have lg x := (gval_check_map_l OP Z h ha l lc x (l x)).mpr rfl
  have lg' x := (gval_check_map_l OY ZE k hd l' lc' x (l' x)).mpr rfl
  have eq x : f (l x) = l' (i x) := ((fg x (l x)).mp (lg x)).unique_l OY ZE k (lg' (i x))
  exact cr_top_agree_l Z ZE hw hw' fa fa' p p' name name' h k l l' lg lg'
    f fi fo ff (eq ω) (eq δ) (eq r) real

/-! ## 有限参数反射同时构造两步比较的实际滤子 -/

private noncomputable def cr_sign_d (s : Bool) (p : Prop) : Prop := if s then p else ¬ p

private noncomputable def cr_checked_m : Fin 6 → Term 19 := fun i => Term.bound ([0,1,5,6,8,9].get i)
private noncomputable def cr_names_m : Fin 6 → Term 19 := fun i => Term.bound ⟨13 + i.val,by omega⟩

section
variable (z : M.Models ZF) (s : Bool)

attribute [local simp] Formula.isUncountableCardinal

private set_predicate Cr_small_input_fields_d / cr_small_input_m
    (ω A W o κ P R τ x r Q U b w a p v y c) bound in M
    using z, z.1, (ZF.modelsKP z), (kp_pair_l (ZF.modelsKP z)) satisfies cr_small_input_read_l :=
  ⟪Formula.satisfies_isOmega_iff(ω) ∧ Formula.satisfies_isFunctionFromTo_iff(A, ω, W) ∧
    (∀ t ∈ o, ⊥) ∧ entry_sat_l(o, κ, A) ∧ Formula.satisfies_isUncountableCardinal_iff(ω, κ) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(Q, κ) ∧ fp_product_sat_l(ω, A, P, R) ∧ rp_name_sat_l(ω, A, P, τ) ∧
    (∀ q ∈ Q, entry_sat_l(q, b, U)) ∧ check_sat_l(b, ω, w) ∧ check_sat_l(b, A, a) ∧
    check_sat_l(b, P, p) ∧ check_sat_l(b, R, v) ∧ check_sat_l(b, x, y) ∧ check_sat_l(b, r, c) ∧
    (if s then cr_top_sat_l(ω, x, P, R, τ, r) else ¬ cr_top_sat_l(ω, x, P, R, τ, r))⟫

private set_predicate Cr_small_output_fields_d / cr_small_output_m (ω A P R x r) bound in M
    using z, z.1, (ZF.modelsKP z), (kp_pair_l (ZF.modelsKP z)) satisfies cr_small_output_read_l :=
  ⟪∀ σ, rp_name_sat_l(ω, A, P, σ) →
    (if s then cr_top_sat_l(ω, x, P, R, σ, r) else ¬ cr_top_sat_l(ω, x, P, R, σ, r))⟫

end

private theorem cr_small_input_closed_l (s : Bool) : (cr_small_input_m s).FreeClosed :=
  cr_small_input_m_freeClosed s

private theorem cr_small_output_closed_l (s : Bool) : (cr_small_output_m s).FreeClosed :=
  cr_small_output_m_freeClosed s

private theorem cr_small_input_sat_l (z : M.Models ZF) (s : Bool) (ρ : Env M 19) :
    let a := ρ.bound
    let J := kp_pair_l (ZF.modelsKP z)
    Formula.satisfies ρ (cr_small_input_m s) ↔
      M.IsOmega (a 0) ∧ M.IsSetFunctionFromTo J (a 1) (a 0) (a 2) ∧
      (∀ x, ¬ M.mem x (a 3)) ∧ Entry_d M (a 3) (a 4) (a 1) ∧
      M.IsUncountableCardinal J (a 0) (a 4) ∧ M.CardinalLessOrEqual J (a 10) (a 4) ∧
      Fp_product_d z (a 0) (a 1) (a 5) (a 6) ∧ Rp_name_d z (a 0) (a 1) (a 5) (a 7) ∧
      (∀ q, M.mem q (a 10) → Entry_d M q (a 12) (a 11)) ∧
      (∀ i, Check_d M (a 12) ((cr_checked_m i).eval ρ) ((cr_names_m i).eval ρ)) ∧
      cr_sign_d s (Cr_top_d (a 0) (a 8) (a 5) (a 6) (a 7) (a 9)) := by
  rw [cr_small_input_read_l z s, Cr_small_input_fields_d]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p⟩
    exact_pack ⟨a,b,c,d,e,f,g,h,i,Fin.cases j (Fin.cases k (Fin.cases l (Fin.cases m
      (Fin.cases n (Fin.cases o (fun j => Fin.elim0 j)))))),p⟩
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k⟩
    exact_pack ⟨a,b,c,d,e,f,g,h,i,j 0,j 1,j 2,j 3,j 4,j 5,k⟩

private theorem cr_small_output_sat_l (z : M.Models ZF) (s : Bool) (ρ : Env M 6) :
    Formula.satisfies ρ (cr_small_output_m s) ↔
      ∀ σ, Rp_name_d z (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) σ →
        cr_sign_d s (Cr_top_d (ρ.bound 0) (ρ.bound 4) (ρ.bound 2) (ρ.bound 3) σ (ρ.bound 5)) :=
  cr_small_output_read_l z s ρ

/-- 从原小偏序的顶条件直接强迫逐码不变性。比较用的两个全乘积泛型由可数反例
    模型内部的原偏序产生，应用方毋须供应可数性、测度或额外泛型。 -/
theorem cr_small_top_l {ω η P R W o κ Q T b σ δ r : M.Domain}
    (hw : M.IsOmega ω) (fa : M.IsSetFunctionFromTo I η ω W)
    (empty : ∀ x, ¬ M.mem x o) (row : Entry_d M o κ η)
    (card : M.IsUncountableCardinal I ω κ) (size : M.CardinalLessOrEqual I Q κ)
    (p : Fp_product_d Z ω η P R) (name : Rp_name_d Z ω η P σ)
    (O : Cond_order_d M Q T Q) (top : ∀ q, M.mem q Q → Entry_d M q b T)
    {S : M.Domain → Prop} (g : Generic_d M Q T Q S) (hb : S b)
    (i : M.Domain → (ext M Z Q T Q S).Domain)
    (ig : ∀ x, Gval_d M Q T Q S x (i x))
    {σ' : (ext M Z Q T Q S).Domain}
    (name' : Rp_name_d (preserves_zf_l O Z g) (i ω) (i η) (i P) σ') :
    Cr_top_d ω δ P R σ r ↔ Cr_top_d (i ω) (i δ) (i P) (i R) σ' (i r) := by
  let targets : Fin 6 → M.Domain := fun j => [ω,η,P,R,δ,r].get j
  have hbQ := (g.proper b hb).1
  have names j : ∃ t, Check_d M b (targets j) t := by
    obtain_dep ⟨t,ht,_,_⟩ := zf_check_l M Z hbQ (targets j)
    exact ⟨t,ht⟩
  obtain ⟨τ,ck⟩ := Classical.axiomOfChoice names
  let ρ : Env M 19 := ⟨fun j => ([ω,η,W,o,κ,P,R,σ,δ,r,Q,T,b] ++ List.ofFn τ).get j,fun _ => b⟩
  have facts (j : Fin 6) : Check_d M b ((cr_checked_m j).eval ρ) ((cr_names_m j).eval ρ) := by
    exact Fin.cases (ck 0) (Fin.cases (ck 1) (Fin.cases (ck 2) (Fin.cases (ck 3)
      (Fin.cases (ck 4) (Fin.cases (ck 5) (fun k => Fin.elim0 k)))))) j
  have transfer (s : Bool) (sg : cr_sign_d s (Cr_top_d ω δ P R σ r)) :
      cr_sign_d s (Cr_top_d (i ω) (i δ) (i P) (i R) σ' (i r)) := by
    have raw := (cr_small_input_sat_l Z s ρ).mpr
      ⟨hw,fa,empty,row,card,size,p,name,top,facts,sg⟩
    have Hnames (j : Fin 6) : Name_d M Q ((cr_names_m j).eval ρ) :=
      check_name_l M (check_range_l M Z) hbQ (facts j)
    have force := forces_of_countable_generics_l (Γ := ZFC)
      (cr_small_output_m s) (cr_small_output_closed_l s) (cr_small_input_m s) (cr_small_input_closed_l s)
      cr_names_m (.bound 10) (.bound 11) (.bound 10) (.bound 12) (fun _ => rfl) rfl rfl rfl rfl
      (by
        intro N zN cN enum υ ON _ hbN _ context H h hbh Ξ values
        obtain_dep ⟨l,onto⟩ := enum
        obtain_dep ⟨hwN,fn,emptyN,rowN,cardN,sizeN,pN,nameN,topN,ch,truthN⟩ :=
          (cr_small_input_sat_l zN s υ).mp context
        let a := υ.bound
        let E := ext N zN (a 10) (a 11) (a 10) H
        let zE := preserves_zf_l ON zN h
        obtain_dep ⟨j,jc,jf,ji⟩ := check_map_l ON zN h hbh
        have hwE : E.IsOmega (j (a 0)) := image_omega_l (hEN := zE.1) j ji jf zN
          (internal_foundation_l ON zN h) hwN (fun t => KP.difference_exists_d (ZF.modelsKP zE) t (j (a 0)))
        have pE := pN.ground_image_l zN zE j ji jf hwN hwE fn
        obtain_dep ⟨l',onto'⟩ := extension_countable_l zN (B := a 10) (R := a 11) (z := a 10) (G := H) l onto
        have pos := (image_member_l j ji jf).mpr (pN.empty_top_l zN hwN emptyN).1
        have ne : j (a 3) ≠ j (a 5) := fun eq => KP.mem_irrefl_d (ZF.modelsKP zE) _ (eq ▸ pos)
        obtain_dep ⟨K,k,_⟩ := internal_generic_l (pE.order_l zE) l' onto' pos ne
        let ζ : Env E 6 := ⟨fun m => j ((cr_checked_m m).eval υ),fun _ => j (a 12)⟩
        have equal : ζ.bound = Ξ.bound := funext fun m => qval_unique_l (jc _ _ (ch m)) (values m)
        apply (Formula.closed_env_l _ (cr_small_output_closed_l s) equal).mp
        apply (cr_small_output_sat_l zE s ζ).mpr
        intro t nt
        have same := cr_small_top_generic_l cN (δ := a 8) (r := a 9)
          hwN fn emptyN rowN cardN sizeN pN nameN ON topN h hbh
          j ji jf jc k nt
        cases s
        · exact fun h => truthN (same.mpr h)
        · exact same.mp truthN)
      Z zC ρ O Hnames hbQ (g.proper b hb).2 raw
    let ξ : Env (ext M Z Q T Q S) 6 := ⟨fun j => i ((cr_checked_m j).eval ρ),fun _ => i b⟩
    have hvalues (j : Fin 6) : Qval_d M Q T Q S ((cr_names_m j).eval ρ) (ξ.bound j) := by
      obtain_dep ⟨l,lc,_,_⟩ := check_map_l O Z g hb
      have eq := (gval_check_map_l O Z g hb l lc _ _).mp (ig ((cr_checked_m j).eval ρ))
      change Qval_d M Q T Q S ((cr_names_m j).eval ρ) (i ((cr_checked_m j).eval ρ))
      exact eq ▸ lc _ _ (facts j)
    have hold := (forcing_closed_truth_l Z O g _ (cr_small_output_closed_l s)
      (⟨fun j => (cr_names_m j).eval ρ,ρ.free⟩ : Env M 6) ξ hvalues).mp ⟨b,hb,force⟩
    exact (cr_small_output_sat_l (preserves_zf_l O Z g) s ξ).mp hold σ' name'
  classical
  constructor
  · exact transfer true
  · intro h
    apply Classical.byContradiction
    intro hn
    exact transfer false hn h

end YesMetaZFC.SetTheory.Stationary
