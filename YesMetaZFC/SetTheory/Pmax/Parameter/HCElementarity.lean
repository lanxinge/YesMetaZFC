import YesMetaZFC.SetTheory.Pmax.Parameter.HCCover
import YesMetaZFC.SetTheory.Pmax.Parameter.HCFormulaTruth
import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealObjectTransport
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateIteration
import YesMetaZFC.SetTheory.Pmax.Parameter.HCNativeEncode

/-! # 实际迭代行的 HC 初等性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Descriptive
universe u
variable {M : Structure.{u}}

/-- 对完整有限公式归纳，唯一的量词工作是回收地面见证。 -/
theorem kh_truth_restrict_l {A A' : M.Domain} {P Q : M.Domain → Prop}
    (sub : ∀ x, P x → Q x) (trace : ∀ x, P x → (M.mem x A' ↔ M.mem x A))
    (recover : ∀ {n : Nat} (φ : Kh_form_m (n+1)) (v : Fin n → M.Domain), (∀ i, P (v i)) →
      Kh_truth_d A Q (.existsE φ) v → ∃ x, P x ∧ Kh_truth_d A Q φ (Fin.cases x v))
    {n : Nat} (φ : Kh_form_m n) (v : Fin n → M.Domain) (pv : ∀ i, P (v i)) :
    Kh_truth_d A' P φ v ↔ Kh_truth_d A Q φ v := by
  induction φ with
  | falsum => rfl
  | equal _ _ => rfl
  | member _ _ => rfl
  | holds i => exact trace (v i) (pv i)
  | neg _ ih => exact not_congr (ih v pv)
  | conj _ _ ih jh => exact and_congr (ih v pv) (jh v pv)
  | existsE φ ih =>
    constructor
    · rintro ⟨x,px,h⟩
      exact ⟨x,sub x px,(ih (Fin.cases x v) (Fin.cases px pv)).mp h⟩
    · intro yes
      obtain_dep ⟨x,px,h⟩ := recover φ v pv yes
      exact ⟨x,px,(ih (Fin.cases x v) (Fin.cases px pv)).mpr h⟩

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 准备后真实迭代行的 HC 保持带 A 公式。编码、坍塌和量词见证都在同一行内构造。 -/
theorem kc_hc_stage_l {ω X a R Y e U l j A A' B C C' L J : M.Domain}
    (hw : M.IsOmega ω) (wf : WellFounded M.mem) (dc : Dc_d I ω)
    (ba : Baire_d I ω B) (subA : M.MemberSubset A B)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d I a X R) (dst : Smem_d I e Y U)
    (iterate : Smap_d I ω a e X Y j)
    (theory : (smdl_structure_l I (R := R) src.1.2.1).Models Il_source_axiom_d)
    (rank : (smdl_structure_l I (R := R) src.1.2.1).SatisfiesSentence mh_branch_rank_s)
    (wX : M.mem ω X) (lX : M.mem L X) (jX : M.mem J X)
    (cc : Rd_entry_d C C' j)
    (prod : M.IsCartesianProduct I L ω ω) (fn : M.IsSetFunctionFromTo I J L ω)
    (table : ∀ i k n, Kq_pair_d L J i k n ↔ M.mem i ω ∧ M.mem k ω ∧ Oc_pair_d I i k n)
    (realsX : ∀ x, M.mem x X → (M.mem x C ↔ Fn0_d ω ω x))
    (trace : ∀ x, M.mem x Y → (M.mem x A' ↔ M.mem x A))
    (charts : ∀ n (φ : Rt_form_m n), Nonempty (Kq_stage_template_d I ω A B Y l j φ))
    {n : Nat} (φ : Kh_form_m n) (v : Fin n → M.Domain) (hv : ∀ i, Kh_counted_in_d Y ω (v i)) :
    Kh_truth_d A' (Kh_counted_in_d Y ω) φ v ↔ Kh_truth_d A (Kh_counted_d ω) φ v := by
  classical
  have Breal r := (ba.2 r).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩
  have ww := iterate.omega_l I Z hw trX trY src dst wX
  have wY := iterate.1.1.output_mem_of_pairMember ww
  obtain_dep ⟨z,hz,zw⟩ := hw.1.1
  have zY := trY ω wY z zw
  have ty := iterate.native_models_l Z hw src.1 dst.1 theory
  obtain_dep ⟨kY,weak,_,_,th,_⟩ := il_source_theory_l Z wf hw dst trY ty
  have alg := th.algebra_l I kp trY dst
  have ⟨ll,jj⟩ := kq_pair_fixed_l Z hw trX trY src dst iterate wX lX jX prod fn
  have lY := iterate.1.1.output_mem_of_pairMember ll
  have jY := iterate.1.1.output_mem_of_pairMember jj
  obtain_dep ⟨f,g,fY,gY,index⟩ := kc_index_native_l Z dst trY weak.sep hw wY lY jY prod table
  have code x (hx : Kh_counted_in_d Y ω x) : ∃ b, M.mem b Y ∧ M.mem b B ∧ Kh_name_d ω z f g b x := by
    obtain_dep ⟨T,tY,h,hY,cover⟩ := hx
    obtain_dep ⟨b,bY,bf,D,F,_,_,cert⟩ := kc_encode_native_l Z dst trY weak.sep alg hw hz zw
      wY lY fY gY tY hY prod index cover
    exact_pack ⟨b,bY,(Breal b).mpr bf,D,T,F,cert⟩
  apply kh_truth_restrict_l (fun x ⟨T,_,h,_,c⟩ => ⟨T,h,c⟩)
    (fun x hx => trace x (hx.mem_l trY)) _ φ v hv
  intro n ψ w hw₀ truth
  let b (i : Fin n) := Classical.choose (code (w i) (hw₀ i))
  have br i : M.mem (b i) Y ∧ M.mem (b i) B ∧ Kh_name_d ω z f g (b i) (w i) :=
    Classical.choose_spec (code (w i) (hw₀ i))
  let u := rt_arguments_l f g b
  let p : Fin (n+2) := 0
  let q : Fin (n+2) := 1
  let τ (i : Fin n) : Fin (n+2) := i.succ.succ
  let τ' : Fin (n+1) → Fin ((n+2)+1) := Fin.cases 0 fun i => (τ i).succ
  let child := kc_hc_compile_m ψ p.succ q.succ τ'
  let guard := kc_rt_rename_m kc_valid_t (fun k => [p.succ,q.succ,0].get k)
  let body := Rt_form_m.conj guard child
  have full : Rt_truth_d A B (.existsR body) u :=
    (kc_hc_compile_truth_l Z hw dc hz zw Breal subA (.existsE ψ) p q τ u w index (fun i => (br i).2.2)).mpr truth
  obtain ⟨row⟩ := charts ((n+2)+1) body
  have uY : ∀ i, M.mem (u i) Y := Fin.cases fY (Fin.cases gY fun i => (br i).1)
  have uB : ∀ i, M.mem (u i) B :=
    Fin.cases ((Breal f).mpr index.fst) (Fin.cases ((Breal g).mpr index.snd) fun i => (br i).2.1)
  obtain_dep ⟨c,cY,cB,y⟩ := kq_stage_witness_prepared_l Z hw wf ba trX trY src dst iterate theory rank
    wX lX jX cc prod fn table realsX row u uY uB full
  have valid := (kc_guard_truth_l u p q c).mp y.1
  obtain_dep ⟨D,T,F,x,dY,tY,FY,xY,cert⟩ := kc_collapse_native_l Z dst trY kY weak.sep hw dc hz zw
    wY lY fY gY cY prod index.fst index.snd Breal valid
  obtain_dep ⟨h,hY,cover⟩ := kc_iso_cover_in_l Z trY dst kY wY zY fY gY cY dY tY FY xY cert
  let u' : Fin ((n+2)+1) → M.Domain := Fin.cases c u
  let w' : Fin (n+1) → M.Domain := Fin.cases x w
  have idx : Kc_index_d I ω (u' p.succ) (u' q.succ) := index
  have names : ∀ i, Kh_name_d ω z (u' p.succ) (u' q.succ) (u' (τ' i)) (w' i) :=
    Fin.cases (show Kh_name_d ω z f g c x from ⟨D,T,F,cert⟩) (fun i => (br i).2.2)
  exact ⟨x,⟨T,tY,h,hY,cover⟩,
    (kc_hc_compile_truth_l Z hw dc hz zw Breal subA ψ p.succ q.succ τ' u' w' idx names).mp y.2⟩

end YesMetaZFC.SetTheory.Pmax
