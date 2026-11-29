import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealCollapse

/-! # 从已有自然数表在初始壳内取得实数码坐标 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative
universe u
variable {M : Structure.{u}}

private set_predicate Kc_columns_d / kc_columns_m (ω L J f g) in M :=
  ⟪Fn0_d(ω,ω,f) ∧ Fn0_d(ω,ω,g) ∧ ∀ k ∈ ω, ∀ i ∈ ω, ∀ j ∈ ω,
    (rd_entry0_sat_l(k,i,f) ∧ rd_entry0_sat_l(k,j,g)) ↔ Kq_pair_d(L,J,i,j,k)⟫

private theorem kc_columns_delta_l {n} (ω L J f g : Term n) : (kc_columns_m ω L J f g).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _
    (.iff (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) (kq_pair_delta_l ..))))))

variable (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

/-- 两列实际函数由已在初始壳中的配对表定义，不需重新选择壳。 -/
theorem kc_index_in_source_l {ω θ K X a R d S l L J : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hK : H_d I θ K)
    (trX : M.TransitiveSet X) (src : Smem_d I a X R) (top : Smem_d I d K S)
    (inverse : Smap_d I ω a d X K l) (wX : M.mem ω X) (lX : M.mem L X) (jX : M.mem J X)
    (prod : M.IsCartesianProduct I L ω ω) (fn : M.IsSetFunctionFromTo I J L ω)
    (table : ∀ i j k, Kq_pair_d L J i j k ↔ M.mem i ω ∧ M.mem j ω ∧ Oc_pair_d I i j k) :
    ∃ f, M.mem f X ∧ ∃ g, M.mem g X ∧ Kc_index_d I ω f g := by
  have trK := ZF.h_transitive_l I Z hK
  have ww := inverse.omega_l I Z hw trX trK src top wX
  have ⟨ll,jj⟩ := kq_pair_fixed_l Z hw trX trK src top inverse wX lX jX prod fn
  let L₀ := smdl_structure_l I (R := R) src.1.2.1
  let N := smdl_structure_l I (R := S) top.1.2.1
  let v : Fin 3 → M.Domain := fun i => [ω,L,J].get i
  have points : ∀ i, Rd_entry_d (v i) (v i) l :=
    Fin.cases ww (Fin.cases ll (Fin.cases jj (fun i => Fin.elim0 i)))
  let ρ : Env L₀ 3 := ⟨fun i => ⟨v i,inverse.1.1.input_mem_of_pairMember (points i)⟩,fun _ => ⟨ω,wX⟩⟩
  let σ : Env N 3 := ⟨fun i => ⟨v i,inverse.1.1.output_mem_of_pairMember (points i)⟩,
    fun _ => ⟨ω,inverse.1.1.output_mem_of_pairMember ww⟩⟩
  let body : Formula 1 5 := kc_columns_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
  let ψ : Formula 1 3 := .existsE (.existsE body)
  have read {C c Q : M.Domain} (sm : Smem_d I c C Q) (tr : M.TransitiveSet C)
      (η : Env (smdl_structure_l I (R := Q) sm.1.2.1) 3)
      (values : ∀ i, (η.bound i).val = v i) :
      Formula.satisfies η ψ ↔ ∃ f, M.mem f C ∧ ∃ g, M.mem g C ∧ Kc_columns_d ω L J f g := by
    have read_body (f g : (smdl_structure_l I (R := Q) sm.1.2.1).Domain) :
        Formula.satisfies ((η.push f).push g) body ↔ Kc_columns_d ω L J f.val g.val := by
      have sat := (smem_delta_image_l I sm tr (kc_columns_delta_l ..) ((η.push f).push g)).trans
        (kc_columns_sat_l Z.1 _ (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest)
      change Formula.satisfies ((η.push f).push g) body ↔
        Kc_columns_d (η.bound 0).val (η.bound 1).val (η.bound 2).val f.val g.val at sat
      rw [values 0,values 1,values 2] at sat
      exact sat
    simp only [ψ,Formula.satisfies_exists_iff,read_body]
    exact ⟨fun ⟨f,g,h⟩ => ⟨f.val,f.property,g.val,g.property,h⟩,fun ⟨f,fC,g,gC,h⟩ => ⟨⟨f,fC⟩,⟨g,gC⟩,h⟩⟩
  have closed : ψ.FreeClosed := by simp -implicitDefEqProofs [ψ,body,kc_columns_m,Definitional.Formula.FreeClosed]
  obtain ⟨f,g,index⟩ := kc_index_exists_l Z hw
  have wK := ZF.h_ordinal_l I Z lim hK wθ
  have small {r} (rf : Fn0_d ω ω r) := kq_function_hmem_l Z hw lim wθ hK wK wK (fn0_function_l kp rf)
  have yes : Kc_columns_d ω L J f g :=
    ⟨index.fst,index.snd,fun k _ i _ j _ => (index.read k i j).trans (table i j k).symm⟩
  have reflected := (smap_source_l I Z hw src.1 top.1 inverse ψ closed ρ σ points).mpr
    ((read top trK σ (fun _ => rfl)).mpr ⟨f,small index.fst,g,small index.snd,yes⟩)
  obtain ⟨p,pX,q,qX,h⟩ := (read src trX ρ (fun _ => rfl)).mp reflected
  refine ⟨p,pX,q,qX,h.1,h.2.1,fun k i j => ⟨?_,?_⟩⟩
  · intro ij
    obtain ⟨kw,iw⟩ := h.1.bound_l ij.1
    have jw := (h.2.1.bound_l ij.2).2
    exact (table i j k).mp ((h.2.2 k kw i iw j jw).mp ij)
  · rintro ⟨iw,jw,code⟩
    exact (h.2.2 k (oc_pair_natural_l I Z hw iw jw code) i iw j jw).mpr ((table i j k).mpr ⟨iw,jw,code⟩)

/-- 沿已有模板图使用的同一套种子，一次固定每个迭代行的两列实参数。 -/
theorem kc_stage_codes_l {ω θ K d S X a R Y e U l j A B L J : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hK : H_d I θ K)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (top : Smem_d I d K S) (src : Smem_d I a X R) (dst : Smem_d I e Y U)
    (inverse : Smap_d I ω a d X K l) (iterate : Smap_d I ω a e X Y j)
    (wX : M.mem ω X) (lX : M.mem L X) (jX : M.mem J X)
    (prod : M.IsCartesianProduct I L ω ω) (fn : M.IsSetFunctionFromTo I J L ω)
    (table : ∀ i k n, Kq_pair_d L J i k n ↔ M.mem i ω ∧ M.mem k ω ∧ Oc_pair_d I i k n)
    (Breal : ∀ r, M.mem r B ↔ Fn0_d ω ω r) :
    ∃ f g, Kc_index_d I ω f g ∧ M.mem f Y ∧ M.mem g Y ∧
      ∀ b, M.mem b Y → M.mem b B → Rt_truth_d A B kc_valid_t (fun i => [f,g,b].get i) →
        ∃ z, (∀ x, ¬ M.mem x z) ∧ ∃ D, M.mem D Y ∧ ∃ T, M.mem T Y ∧ ∃ F, M.mem F Y ∧
          ∃ x, M.mem x Y ∧ Kc_iso_d ω z f g b D T F x := by
  obtain ⟨f,fX,g,gX,h⟩ := kc_index_in_source_l Z hw lim wθ hK trX src top inverse wX lX jX prod fn table
  have ww := iterate.omega_l I Z hw trX trY src dst wX
  have nat := iterate.natural_l Z hw trX trY src dst wX
  have inside {r} (rX : M.mem r X) (rf : Fn0_d ω ω r) : M.mem r Y :=
    iterate.1.1.output_mem_of_pairMember (iterate.fixed_function_l Z hw trX trY src dst ww nat wX rX rf
      (fun _ y xy => nat y (rf.bound_l xy).2))
  exact ⟨f,g,h,inside fX h.fst,inside gX h.snd,fun b bY bB valid =>
    kc_stage_collapse_l Z hw dc lim wθ hK trX trY top src dst inverse iterate wX fX gX h
      Breal bY ((Breal b).mp bB) valid⟩

end YesMetaZFC.SetTheory.Pmax
