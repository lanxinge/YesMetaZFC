import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealCollapse
import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealObject

section _merged_0_HCRealStage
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
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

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
  obtain_dep ⟨f,g,index⟩ := kc_index_exists_l Z hw
  have wK := ZF.h_ordinal_l I Z lim hK wθ
  have small {r} (rf : Fn0_d ω ω r) := kq_function_hmem_l Z hw lim wθ hK wK wK (fn0_function_l kp rf)
  have yes : Kc_columns_d ω L J f g :=
    ⟨index.fst,index.snd,fun k _ i _ j _ => (index.read k i j).trans (table i j k).symm⟩
  have reflected := (smap_source_l I Z hw src.1 top.1 inverse ψ closed ρ σ points).mpr
    ((read top trK σ (fun _ => rfl)).mpr ⟨f,small index.fst,g,small index.snd,yes⟩)
  obtain_dep ⟨p,pX,q,qX,h⟩ := (read src trX ρ (fun _ => rfl)).mp reflected
  refine_pack ⟨p,pX,q,qX,h.1,h.2.1,fun k i j => ⟨?_,?_⟩⟩
  · intro ij
    obtain_dep ⟨kw,iw⟩ := h.1.bound_l ij.1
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
  obtain_dep ⟨f,fX,g,gX,h⟩ := kc_index_in_source_l Z hw lim wθ hK trX src top inverse wX lX jX prod fn table
  have ww := iterate.omega_l I Z hw trX trY src dst wX
  have nat := iterate.natural_l Z hw trX trY src dst wX
  have inside {r} (rX : M.mem r X) (rf : Fn0_d ω ω r) : M.mem r Y :=
    iterate.1.1.output_mem_of_pairMember (iterate.fixed_function_l Z hw trX trY src dst ww nat wX rX rf
      (fun _ y xy => nat y (rf.bound_l xy).2))
  exact_pack ⟨f,g,h,inside fX h.fst,inside gX h.snd,fun b bY bB valid =>
    kc_stage_collapse_l Z hw dc lim wθ hK trX trY top src dst inverse iterate wX fX gX h
      Breal bY ((Breal b).mp bB) valid⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_HCRealStage

section _merged_1_HCRealObjectTransport
/-! # 实际可数传递覆盖的编码随源壳运输 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive Relative
universe u
variable {M : Structure.{u}}

/-- 全局编码能力只对片段自身已有的可数覆盖作断言。 -/
noncomputable def Kc_coding_d (X ω z f g : M.Domain) : Prop :=
  ∀ T, M.mem T X → ∀ h, M.mem h X → ∀ x, M.mem x X → Kc_cover_d ω T h x →
    ∃ b, M.mem b X ∧ Fn0_d ω ω b ∧ ∃ D, M.mem D X ∧ ∃ F, M.mem F X ∧ Kc_iso_d ω z f g b D T F x

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 只使用遗传片段的积和子集闭包界住码、编号域及同构图。 -/
theorem kc_coding_hmem_l {ω θ X z f g : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hX : H_d I θ X)
    (zw : M.mem z ω) (index : Kc_index_d I ω f g) : Kc_coding_d X ω z f g := by
  intro T tX h _ x _ cover
  obtain_dep ⟨b,D,F,bin,cert⟩ := kc_object_encode_l Z hw zw index cover
  have wX := ZF.h_ordinal_l I Z lim hX wθ
  have dX := ZF.h_subsets_l I Z lim hX wX D cert.1
  exact_pack ⟨b,kq_function_hmem_l Z hw lim wθ hX wX wX (fn0_function_l kp bin.1),bin.1,D,dX,F,
    kq_function_hmem_l Z hw lim wθ hX dX tX (fn0_function_l kp cert.fn_l),cert⟩

private noncomputable def kc_coding_m : Formula 1 4 :=
  let core : Formula 1 10 := kc_iso_m (.bound 6) (.bound 7) (.bound 8) (.bound 9)
    (.bound 2) (.bound 1) (.bound 5) .newest (.bound 3)
  let body : Formula 1 7 := .imp (kc_cover_m (.bound 3) (.bound 2) (.bound 1) .newest)
    (.existsE (.conj (fn0_m (.bound 4) (.bound 4) .newest) (.existsE (.existsE core))))
  .forallE (.forallE (.forallE body))

private theorem kc_coding_model_l {X a R : M.Domain} (src : Smem_d I a X R) (tr : M.TransitiveSet X)
    (ρ : Env (smdl_structure_l I (R := R) src.1.2.1) 4) :
    Formula.satisfies ρ kc_coding_m ↔ Kc_coding_d X (ρ.bound 0).val (ρ.bound 1).val (ρ.bound 2).val (ρ.bound 3).val := by
  let N := smdl_structure_l I (R := R) src.1.2.1
  let ω := (ρ.bound 0).val
  let z := (ρ.bound 1).val
  let f := (ρ.bound 2).val
  let g := (ρ.bound 3).val
  have cover (T h x : N.Domain) : Formula.satisfies (((ρ.push T).push h).push x)
      (kc_cover_m (.bound 3) (.bound 2) (.bound 1) .newest) ↔ Kc_cover_d ω T.val h.val x.val :=
    (smem_delta_image_l I src tr (kc_cover_delta_l ..) _).trans (kc_cover_sat_l Z.1 ..)
  have real (T h x b : N.Domain) : Formula.satisfies ((((ρ.push T).push h).push x).push b)
      (fn0_m (.bound 4) (.bound 4) .newest) ↔ Fn0_d ω ω b.val :=
    (smem_delta_image_l I src tr (fn0_delta_l ..) _).trans (fn0_sat_l Z.1 ..)
  have iso (T h x b D F : N.Domain) : Formula.satisfies ((((((ρ.push T).push h).push x).push b).push D).push F)
      (kc_iso_m (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 2) (.bound 1) (.bound 5) .newest (.bound 3)) ↔
        Kc_iso_d ω z f g b.val D.val T.val F.val x.val :=
    (smem_delta_image_l I src tr (kc_iso_delta_l ..) _).trans (kc_iso_sat_l Z.1 ..)
  simp only [kc_coding_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,cover,real,iso,Kc_coding_d]
  constructor
  · intro h T tX e eX x xX c
    obtain_dep ⟨b,bf,D,F,cert⟩ := h ⟨T,tX⟩ ⟨e,eX⟩ ⟨x,xX⟩ c
    exact_pack ⟨b.val,b.property,bf,D.val,D.property,F.val,F.property,cert⟩
  · intro h T e x c
    obtain_dep ⟨b,bX,bf,D,dX,F,fX,cert⟩ := h T.val T.property e.val e.property x.val x.property c
    exact ⟨⟨b,bX⟩,bf,⟨D,dX⟩,⟨F,fX⟩,cert⟩

/-- 有限的实际编码句沿完整初等图保持。 -/
theorem kc_coding_move_l {ω X a R Y d S j : M.Domain} (hw : M.IsOmega ω)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d I a X R) (dst : Smem_d I d Y S) (map : Smap_d I ω a d X Y j)
    {v w : Fin 4 → M.Domain} (points : ∀ i, Rd_entry_d (v i) (w i) j) :
    Kc_coding_d X (v 0) (v 1) (v 2) (v 3) ↔ Kc_coding_d Y (w 0) (w 1) (w 2) (w 3) := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let N := smdl_structure_l I (R := S) dst.1.2.1
  let e := map.1.1
  let ρ : Env L 4 := ⟨fun i => ⟨v i,e.input_mem_of_pairMember (points i)⟩,
    fun _ => ⟨v 0,e.input_mem_of_pairMember (points 0)⟩⟩
  let σ : Env N 4 := ⟨fun i => ⟨w i,e.output_mem_of_pairMember (points i)⟩,
    fun _ => ⟨w 0,e.output_mem_of_pairMember (points 0)⟩⟩
  have closed : kc_coding_m.FreeClosed :=
    by simp -implicitDefEqProofs [kc_coding_m,Definitional.Formula.FreeClosed,kc_cover_m,kc_iso_m]
  exact (kc_coding_model_l Z src trX ρ).symm.trans
    ((smap_source_l I Z hw src.1 dst.1 map kc_coding_m closed ρ σ points).trans (kc_coding_model_l Z dst trY σ))

/-- 坍塌后的根在目标内部确实遗传可数，因为逆图在目标的 KP 中构造。 -/
theorem kc_iso_cover_in_l {X a R ω z f g b D T F x : M.Domain}
    (tr : M.TransitiveSet X) (src : Smem_d I a X R)
    (kX : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (wX : M.mem ω X) (zX : M.mem z X) (fX : M.mem f X) (gX : M.mem g X) (bX : M.mem b X)
    (dX : M.mem D X) (tX : M.mem T X) (FX : M.mem F X) (xX : M.mem x X)
    (cert : Kc_iso_d ω z f g b D T F x) : ∃ h, M.mem h X ∧ Kc_cover_d ω T h x := by
  let N := smdl_structure_l I (R := R) src.1.2.1
  let ρ : Env N 9 := ⟨fun i => ([⟨ω,wX⟩,⟨z,zX⟩,⟨f,fX⟩,⟨g,gX⟩,⟨b,bX⟩,⟨D,dX⟩,⟨T,tX⟩,⟨F,FX⟩,⟨x,xX⟩]
    : List N.Domain).get i,fun _ => ⟨ω,wX⟩⟩
  have iso : Kc_iso_d (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) (ρ.bound 4)
      (ρ.bound 5) (ρ.bound 6) (ρ.bound 7) (ρ.bound 8) := by
    let φ := kc_iso_m (.bound (0 : Fin 9)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8)
    have delta : φ.IsDelta0 := kc_iso_delta_l ..
    have sat : Formula.satisfies (image_env_l Subtype.val ρ) φ ↔ Kc_iso_d ω z f g b D T F x :=
      kc_iso_sat_l Z.1 ..
    exact (kc_iso_sat_l kX.1 ..).mp ((smem_delta_image_l I src tr delta ρ).mpr (sat.mpr cert))
  obtain_dep ⟨h,hc⟩ := iso.cover_kp_l kX
  let ξ := ρ.push h
  let ψ := kc_cover_m (.bound (1 : Fin 10)) (.bound 7) .newest (.bound 9)
  have delta : ψ.IsDelta0 := kc_cover_delta_l ..
  have sat : Formula.satisfies (image_env_l Subtype.val ξ) ψ ↔ Kc_cover_d ω T h.val x :=
    kc_cover_sat_l Z.1 ..
  exact ⟨h.val,h.property,sat.mp ((smem_delta_image_l I src tr delta ξ).mp ((kc_cover_sat_l kX.1 ..).mpr hc))⟩

/-- 同一组固定坐标在真实迭代行同时服务于对象编码和背景合法码的坍塌。 -/
theorem kc_stage_objects_l {ω θ K d S X a R Y e U l j A B L J : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hK : H_d I θ K)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (top : Smem_d I d K S) (src : Smem_d I a X R) (dst : Smem_d I e Y U)
    (inverse : Smap_d I ω a d X K l) (iterate : Smap_d I ω a e X Y j)
    (wX : M.mem ω X) (lX : M.mem L X) (jX : M.mem J X)
    (prod : M.IsCartesianProduct I L ω ω) (fn : M.IsSetFunctionFromTo I J L ω)
    (table : ∀ i k n, Kq_pair_d L J i k n ↔ M.mem i ω ∧ M.mem k ω ∧ Oc_pair_d I i k n)
    (Breal : ∀ r, M.mem r B ↔ Fn0_d ω ω r) :
    ∃ z f g, (∀ t, ¬ M.mem t z) ∧ M.mem z ω ∧ Kc_index_d I ω f g ∧
      M.mem f Y ∧ M.mem g Y ∧ Kc_coding_d Y ω z f g ∧
      ∀ b, M.mem b Y → M.mem b B → Rt_truth_d A B kc_valid_t (fun i => [f,g,b].get i) →
        ∃ D, M.mem D Y ∧ ∃ T, M.mem T Y ∧ ∃ F, M.mem F Y ∧
          ∃ x, M.mem x Y ∧ Kc_iso_d ω z f g b D T F x := by
  obtain_dep ⟨z,hz,zw⟩ := hw.1.1
  obtain_dep ⟨f,fX,g,gX,index⟩ := kc_index_in_source_l Z hw lim wθ hK trX src top inverse wX lX jX prod fn table
  have trK := ZF.h_transitive_l I Z hK
  let v : Fin 4 → M.Domain := fun i => [ω,z,f,g].get i
  have points {Y' d' R' j'} (tr : M.TransitiveSet Y') (dst : Smem_d I d' Y' R')
      (map : Smap_d I ω a d' X Y' j') : ∀ i, Rd_entry_d (v i) (v i) j' := by
    have ww := map.omega_l I Z hw trX tr src dst wX
    have nat := map.natural_l Z hw trX tr src dst wX
    have fixed {r} (rX : M.mem r X) (rf : Fn0_d ω ω r) :=
      map.fixed_function_l Z hw trX tr src dst ww nat wX rX rf (fun _ y xy => nat y (rf.bound_l xy).2)
    exact Fin.cases ww (Fin.cases (nat z zw) (Fin.cases (fixed fX index.fst) (Fin.cases (fixed gX index.snd)
      (fun i => Fin.elim0 i))))
  have pl := points trK top inverse
  have pj := points trY dst iterate
  have make := (kc_coding_move_l Z hw trX trY src dst iterate pj).mp
    ((kc_coding_move_l Z hw trX trK src top inverse pl).mpr (kc_coding_hmem_l Z hw lim wθ hK zw index))
  have check := (kc_check_move_l Z hw trX trY src dst iterate pj).mp
    ((kc_check_move_l Z hw trX trK src top inverse pl).mpr (kc_check_hmem_l Z hw dc lim wθ hK hz zw index))
  exact_pack ⟨z,f,g,hz,zw,index,iterate.1.1.output_mem_of_pairMember (pj 2),iterate.1.1.output_mem_of_pairMember (pj 3),
    make,fun b bY bB valid => kc_check_recover_l check Breal bY ((Breal b).mp bB) valid⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_HCRealObjectTransport
