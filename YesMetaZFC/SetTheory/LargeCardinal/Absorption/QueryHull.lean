import YesMetaZFC.Model.Forcing.Collapse.QueryProgram
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.LarUpload
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.Realization
import YesMetaZFC.Model.SetTheory.Reflection.ReflectedSeed
import YesMetaZFC.SetTheory.Descriptive.Topology.Completion
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.TestRun
import YesMetaZFC.Model.Forcing.Collapse.ProductTruthPrefix
import YesMetaZFC.Model.Forcing.Order.QueryAttempt
import YesMetaZFC.Model.Forcing.Functions.ValueIsomorphism
import YesMetaZFC.Model.Forcing.Ground.RealGround
import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.Model.Forcing.Order.QueryContext
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.Tactic.Transfer
open scoped YesMetaZFC.Tactic.Slim

/-! # 有限反射测试壳到真实 L(A, ℝ) 的出口

最终只运输给定的派生模型断言，随后在背景的规范 L(A, ℝ) 中恢复同一见证。
真值运输无需测试模型满足完整 ZFC。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}}
/-! ## 保留原前缀的单向真值正确性

保存端点的模型代码与原源相同，条件域由同一个前缀长度唯一确定。
原 G 的投影方程保持该前缀中的接受关系；原名字及其解释直接进入
同一运行的 8.6 与共同层出口，最后得到真实背景 L(A, ℝ) 中的同一断言。
-/
section
variable (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ ab_lar_prefix_correct_l {c X R cY Y S θ j G : M.Domain} (source : Smem_d I c X R)
    {ω A Q U i n C T D σ : (smdl_structure_l I (R := R) source.1.2.1).Domain}
    (hΩ : M.IsOmega ω.val) (certificate : Zc_model_d I ω.val c X R)
    (xt : M.TransitiveSet X) (count : M.CardinalLessOrEqual I X ω.val)
    (target : Smem_d I cY Y S) (rank : V_d I θ Y) (embed : Smap_d I ω.val c cY X Y j)
    (nativeY : (smdl_structure_l I (R := S) target.1.2.1).Models ZF)
    {B D₀} (baire : Baire_d I ω.val B) (sub : M.MemberSubset D₀ B)
    (ready : Rp_ready_d (ZFC.models_zf_l (certificate.native_l I hZF hΩ)) ω A Q U D)
    (imageD : Rd_entry_d D.val D₀ j)
    (hw : (smdl_structure_l I (R := R) source.1.2.1).IsOmega ω)
    (sequence : Wd_sequence_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (certificate.native_l I hZF hΩ)))) ω A)
    (product : Fp_product_d (ZFC.models_zf_l (certificate.native_l I hZF hΩ)) ω A Q U)
    (generic : Gset_d Q.val U.val Q.val X G)
    (hi : (smdl_structure_l I (R := R) source.1.2.1).mem i ω)
    (succ : (smdl_structure_l I (R := R) source.1.2.1).SuccessorOf n i)
    (stage : Fp_prefix_d (ZFC.models_zf_l (certificate.native_l I hZF hΩ)) ω A n C T)
    (name : Rp_lar_d (ZFC.models_zf_l (certificate.native_l I hZF hΩ)) ω A Q U D σ)
    {a} (φ : Formula 1 (a+2)) (hc : φ.FreeClosed) (x : Fin a → M.Domain)
    (truth : Fp_row_d (ZFC.models_zf_l (certificate.native_l I hZF hΩ)) Subtype.val
      ω Q U C σ (fun p => M.mem p.val G) (fp_pair_truth_m φ) x) :
    Dr_lar_truth_d D₀ B φ x := by
  let N := smdl_structure_l I (R := R) source.1.2.1
  have native := ZFC.models_zf_l (certificate.native_l I hZF hΩ)
  have inj : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have full := smem_full_l I source xt
  have si := image_successor_l (hEN := hZF.1) Subtype.val inj full native.1 succ
  haveₛ⟨m,L,Z,x₀,T₀,α,V,d,W,P,b₀,R₀,π,test,sm,hm,_,hωP,_,_,_,_,_,points,_,
      C₀,Y₀,S₀,B₀,H₀,_,yy,ss,_,_,_,_,_,J,_,_,run,_,r,_,ir,v,vr,em,ec,eX,eR,eA,eQ,eU,image,projection⟩ :=
    ab_test_run_l hZFC hΩ certificate source xt count target rank embed hw sequence product generic
      ((smem_member_l I source.1 source.2 i ω).mp hi) (dr_lar_query_m φ) (dr_lar_query_closed_l hc) x truth.1 (l := 0) Fin.elim0
  have mn := sm.eq hZF.1 si
  have own : M.mem D.val (v 1) := eX.symm ▸ D.property
  obtain ⟨data,correct⟩ := run.lar_row_l hZF hc test hΩ hωP (cY := C₀) (Y := Y₀) (S := S₀)
    target rank nativeY yy ss baire sub ir vr own (points D.val D.property) image imageD embed.1.1.1
  subst c X R
  let N' := smdl_structure_l I (R := v 2) data.model.1.2.1
  have hN := ZFC.models_zf_l (data.theory.native_l I hZF hΩ)
  let ω' : N'.Domain := ⟨ω.val,data.inside.1⟩
  let A' : N'.Domain := ⟨v 4,data.inside.2.1⟩
  let Q' : N'.Domain := ⟨v 5,data.inside.2.2.1⟩
  let U' : N'.Domain := ⟨v 6,data.inside.2.2.2.1⟩
  let n' : N'.Domain := ⟨v 7,data.inside.2.2.2.2.1⟩
  let C' : N'.Domain := ⟨v 8,data.inside.2.2.2.2.2.1⟩
  let T' : N'.Domain := ⟨v 9,data.inside.2.2.2.2.2.2⟩
  have ew : ω' = ω := Subtype.ext rfl
  have ea : A' = A := Subtype.ext eA
  have eq : Q' = Q := Subtype.ext eQ
  have eu : U' = U := Subtype.ext eU
  have en : n' = n := Subtype.ext (em.trans mn)
  haveₛ⟨_,_,_,prefixStage⟩ := (ab_kernel_read_l I data.model data.transitive hN ω' A' Q' U' n' C' T').mp data.kernel
  have stage' : Fp_prefix_d native ω A n C' T' := by
    rw [ew, ea, en] at prefixStage
    exact prefixStage
  have eC : C' = C := native.1.eq_of_same_members C' C (fun p => (stage'.conditions p).trans (stage.conditions p).symm)
  have project : Fp_filter_project_d C.val U.val G (v 11) := (congrArg Subtype.val eC : v 8 = C.val) ▸ projection
  haveₛ⟨sub,g⟩ := (source.generic_code_l I hZF.1 xt (ZF.modelsKP native) Q U Q G).mp generic
  have hn : N.mem n ω := by
    haveₛ⟨n₀,s₀,hn₀⟩ := hw.1.2 i hi
    exact s₀.eq native.1 succ ▸ hn₀
  have read := Smem_d.project_filter_read_l hZF source xt native product stage hn sub project
  have accepts p (hp : N.mem p C) : M.mem p.val G ↔ M.mem p.val (v 11) := by
    constructor
    · intro gp
      exact (read p).mpr ⟨hp,p,gp,Fp_le_d.refl_l (kp_pair_l (ZF.modelsKP native)) p⟩
    · intro gp
      haveₛ⟨_,q,gq,qp⟩ := (read p).mp gp
      have hq := (g.proper q gq).1
      have pp := ((stage.product_read_l native product hn).1 p).mp hp |>.1
      exact g.upward q p gq pp ((product.order q p).mpr ⟨hq,pp,qp⟩)
  have selected : Fp_row_d native Subtype.val ω Q U C σ (fun p => M.mem p.val (v 11)) (fp_pair_truth_m φ) x := by
    haveₛ⟨real,H,gH,frozen,rest⟩ := truth
    exact ⟨real,H,gH,fun p hp => (frozen p hp).trans (accepts p hp),rest⟩
  refine correct σ x ?_ ?_ ?_
  · change Rp_lar_d hN ω' A' Q' U' D σ
    rw [ew,ea,eq,eu]
    exact name
  · change Rp_ready_d hN ω' A' Q' U' D
    rw [ew,ea,eq,eu]
    exact ready
  · change Fp_row_d hN (Subtype.val : N'.Domain → M.Domain) ω' Q' U' C' σ
      (fun p => M.mem p.val (v 11)) (fp_pair_truth_m φ) x
    rw [ew,eq,eu,eC]
    exact selected

/-- 带谓词的 8.5。配对名携带同一实数族及其谓词，只有对局参数需要取共同前缀。 -/
theoremₛ ab_lar_lemma85_l .. (source)
    (hΩ certificate xt count target rank embed nativeY baire sub ready imageD hw sequence product generic name) :
    let N := smdl_structure_l I (R := R) source.1.2.1
    let hN := ZFC.models_zf_l (certificate.native_l I hZF hΩ)
    let H : N.Domain → Prop := fun p => M.mem p.val G
    let E := extension_l N hN Q U Q H
    ∀ K D' Z : E.Domain, Qval_d N Q U Q H σ K → KPair_d E K D' Z →
    ∀ k : N.Domain → E.Domain, (∀ a, Gval_d N Q U Q H a (k a)) →
    ∀ {n} (φ : Formula 1 (n+2)), φ.FreeClosed → ∀ x : Fin n → M.Domain, ∀ y : Fin n → E.Domain,
      (∀ a, Fn0_d ω.val ω.val (x a)) → (∀ a, Fn_read_d Subtype.val k (y a) (x a)) →
      Dr_lar_truth_d D' Z φ y → Dr_lar_truth_d D₀ B φ x := by
  dsimp only
  intro K D' Z value pair k ground n φ hc x y real read truth
  have native := ZFC.models_zf_l (certificate.native_l I hZF hΩ)
  obtain ⟨W,fa⟩ := ab_seq_fn_to_l native sequence.function sequence.domain
  have g := ((source.generic_code_l I hZF.1 xt (ZF.modelsKP native) Q U Q G).mp generic).2
  obtain ⟨i,m,C,T,hi,succ,_,stage,finite⟩ := name.row_prefix_l native Subtype.val hw fa product g
    k ground value pair hc real read truth
  exact ab_lar_prefix_correct_l hZFC source hΩ certificate xt count target rank embed nativeY baire sub ready imageD
    hw sequence product generic hi succ stage name φ hc x finite
/-- 正负根直接上传指定的两个实数，参数点由地嵌入读出。 -/
theoremₛ ab_signed_query_l {c X R cY Y S θ j G x} (source)
    {ω A Q U D B D₀}
    (hΩ certificate xt count target rank embed nativeY baire sub ready imageD)
    (hw sequence product generic) (fx : Fn0_d ω.val ω.val x) :
    let N := smdl_structure_l I (R := R) source.1.2.1
    let hN := ZFC.models_zf_l (certificate.native_l I hZF hΩ)
    let H : N.Domain → Prop := fun p => M.mem p.val G
    ∀ {φ : Qs_program_l}, φ.Closed → ∀ sign a r τ b p,
      Rp_lar_d hN ω A Q U D r → H b → H p → Qs_force_d (qs_answer_m φ sign) Q U r ω a τ b p →
      Fn_value_d hN Subtype.val Q U Q ω τ H x →
      Lq_answer_d hZF φ sign ω.val D₀ a.val x := by
  dsimp only
  intro φ hc sign a r τ b p name hb hp force named
  let N := smdl_structure_l I (R := R) source.1.2.1
  have native := ZFC.models_zf_l (certificate.native_l I hZF hΩ)
  let H : N.Domain → Prop := fun p => M.mem p.val G
  let E := extension_l N native Q U Q H
  have O := product.order_l native
  have g := ((source.generic_code_l I hZF.1 xt (ZF.modelsKP native) Q U Q G).mp generic).2
  have hE := preserves_zf_l O native g
  haveₛ⟨j,y,τy,ground,_,read⟩ := named
  haveₛ⟨Z,rZ⟩ := name_value_l (R := U) (z := Q) (U := H) (name.sym_l native hw product).name
  have sat := (qs_truth_l native O g (qs_answer_closed_l hc sign) (ω := ω) (a := a) hb j ground rZ τy).mp ⟨p,hp,force⟩
  haveₛ⟨A₁,B₁,pair,realA,_,truth⟩ :=
    (qs_answer_sat_l (ZF.modelsKP hE) hc sign envₛ[Z, j ω, j a, y]).mp sat
  haveₛ⟨j₀,checks,jfull,ji⟩ := check_map_l O native g hb
  have ej : j₀ = j := funext fun t => (gval_check_map_l O native g hb j₀ checks t (j t)).mp (ground t)
  subst j₀
  have ni : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have nfull := smem_full_l I source xt
  have fn : Fn0_d ω ω a := by
    change Fn0_d (j ω) (j ω) (j a) at realA
    transferₛ from realA via [delta0_image_l (M := N) (N := E) j ji jfull] using [native.1,hE.1] reading fn0_sat_l
  have real := (smem_fn0_l I hZF.1 source xt ω ω a).mp fn
  have readA := function_read_ground_l (ZF.modelsKP native) hZF.1 hE.1 Subtype.val ni nfull j ji jfull
    (fn0_function_l (ZF.modelsKP native) fn).1.1
  let z : Fin 2 → M.Domain := Fin.cases a.val (fun _ => x)
  let v : Fin 2 → E.Domain := Fin.cases (j a) (Fin.cases y Fin.elim0)
  have reals : ∀ i, Fn0_d ω.val ω.val (z i) := Fin.cases real (fun _ => fx)
  have reads : ∀ i, Fn_read_d (M := M) Subtype.val j (v i) (z i) := Fin.cases readA (Fin.cases read (fun i => Fin.elim0 i))
  exact ⟨B,baire,ab_lar_lemma85_l hZFC source hΩ certificate xt count target rank embed nativeY
    baire sub ready imageD hw sequence product generic name Z A₁ B₁ rZ pair j ground (qs_point_m φ sign)
    (qs_point_closed_l hc sign) z v reals reads truth⟩

/-! ## 分支坍塌源的原乘积资料及同一固定参数上传

Woodin 序列、全乘积及谓词与实数族的配对名字由返回初等图反射。
该图逐点固定内部自然数，因此旧实数参数的关系原像就是原图。
原秩层作为 8.5 的实际返回目标，给出真实 L(A, ℝ) 中关于同一 a、x 的见证。
-/

theoremₛ gh_query_upload_l {φ : Qs_program_l} (hc : φ.Closed) {sign}
    {c X R θ N d H B π j cB RB P' V' G x}
    (source) (trans : M.TransitiveSet X) (rank : V_d I θ X)
    (ω A P V σ a₀ U : (smdl_structure_l I (R := R) source.1.2.1).Domain)
    (hw : M.IsOmega ω.val) (certificate)
    (sequence : Wd_sequence_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (certificate.native_l I hZF hw)))) ω A)
    (product : Fp_product_d (ZFC.models_zf_l (certificate.native_l I hZF hw)) ω A P V)
    (name : Rp_lar_d (ZFC.models_zf_l (certificate.native_l I hZF hw)) ω A P V U σ)
    {B₀} (baire : Baire_d I ω.val B₀) (sub : M.MemberSubset U.val B₀)
    (ready : Rp_ready_d (ZFC.models_zf_l (certificate.native_l I hZF hw)) ω A P V U)
    (fa : Fn0_d ω.val ω.val a₀.val) (fx)
    (h : Gh_collapse_d hZF ω.val c X N d P.val V.val H B π j cB RB P' V' G)
    (hwB : M.mem ω.val B) (A' σ' a' τ' b' p' U' : (smdl_structure_l I (R := RB) h.model.1.2.1).Domain)
    (imageA : Rd_entry_d A.val A'.val π) (imageσ : Rd_entry_d σ.val σ'.val π) (imagea : Rd_entry_d a₀.val a'.val π)
    (imageU : Rd_entry_d U.val U'.val π) (hb : M.mem b'.val G) (hp : M.mem p'.val G)
    (force : Qs_force_d (M := smdl_structure_l I (R := RB) h.model.1.2.1) (qs_answer_m φ sign)
      ⟨P',(h.collapse.function.bound_l h.conditions).2⟩ ⟨V',(h.collapse.function.bound_l h.order).2⟩
      σ' ⟨ω.val,hwB⟩ a' τ' b' p')
    (named : Fn_value_d (ZFC.models_zf_l (h.theory.native_l I hZF hw)) Subtype.val
      ⟨P',(h.collapse.function.bound_l h.conditions).2⟩ ⟨V',(h.collapse.function.bound_l h.order).2⟩
      ⟨P',(h.collapse.function.bound_l h.conditions).2⟩ ⟨ω.val,hwB⟩ τ' (fun p => M.mem p.val G) x) :
    Lq_answer_d hZF φ sign ω.val U.val a₀.val x := by
  let L := smdl_structure_l I (R := R) source.1.2.1
  let C := smdl_structure_l I (R := RB) h.model.1.2.1
  have native := ZFC.models_zf_l (certificate.native_l I hZF hw)
  have small := ZFC.models_zf_l (h.theory.native_l I hZF hw)
  let Ω : C.Domain := ⟨ω.val,hwB⟩
  let P₁ : C.Domain := ⟨P',(h.collapse.function.bound_l h.conditions).2⟩
  let V₁ : C.Domain := ⟨V',(h.collapse.function.bound_l h.order).2⟩
  haveₛ⟨_,omega,_,_⟩ := h.numbers_l via []
  have hΩ : C.IsOmega Ω := omega
  haveₛ⟨g,elem,values⟩ := h.embedding.project_l I hZF hw h.model.1 source.1
  have point (z : C.Domain) (y : M.Domain) (yz : Rd_entry_d y z.val π) : (g z).val = y :=
    h.embedding.1.1.1.2 _ _ _ (values z) ((h.inverse_entries y z.val).mpr yz)
  have gP : g P₁ = P := Subtype.ext (point P₁ P.val h.conditions)
  have gV : g V₁ = V := Subtype.ext (point V₁ V.val h.order)
  have gA : g A' = A := Subtype.ext (point A' A.val imageA)
  have gσ : g σ' = σ := Subtype.ext (point σ' σ.val imageσ)
  have fixedω := h.embedding.omega_l I hZF hw h.transitive trans h.model source hwB
  have fixed n (hn : M.mem n ω.val) := h.embedding.natural_l hZF hw h.transitive trans h.model source hwB n hn
  have gΩ : g Ω = ω := Subtype.ext (h.embedding.1.1.1.2 _ _ _ (values Ω) fixedω)
  have seq' : Wd_sequence_d (kp_pair_l (ZF.modelsKP small)) Ω A' := by
    transferₛ from sequence via elem using [gΩ, gA] reading wd_sequence_sat_l
  have prod' : Fp_product_d small Ω A' P₁ V₁ := by
    transferₛ from product via elem using [gΩ, gA, gP, gV] reading fp_product_sat_l
  have gU : g U' = U := Subtype.ext (point U' U.val imageU)
  have name' : Rp_lar_d small Ω A' P₁ V₁ U' σ' := by
    transferₛ from name via elem using [gΩ,gA,gP,gV,gU,gσ] reading rp_lar_sat_l
  have same : a'.val = a₀.val := h.embedding.relation_preimage_l hZF hw h.transitive trans h.model source fixedω fixed
    ((h.inverse_entries a₀.val a'.val).mpr imagea) ⟨(fn0_function_l (ZF.modelsKP hZF) fa).1.1,fun _ _ edge => fa.bound_l edge⟩
  have ready' : Rp_ready_d small Ω A' P₁ V₁ U' := by
    apply (rp_ready_image_l small native g elem).mpr
    rw [gΩ,gA,gP,gV,gU]
    exact ready
  have query := ab_signed_query_l hZFC h.model hw h.theory h.transitive h.countable source rank h.embedding
    native baire sub ready' ((h.inverse_entries U.val U'.val).mpr imageU) hΩ seq' prod' h.generic fx
    hc sign a' σ' τ' b' p' name' hb hp force named
  exact same ▸ query

end
end YesMetaZFC.SetTheory.LargeCardinal
