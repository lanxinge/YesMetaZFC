import YesMetaZFC.SetTheory.LargeCardinal.Absorption.Realization
import YesMetaZFC.SetTheory.LargeCardinal.Absorption.TestRun
import YesMetaZFC.Model.SetTheory.Reflection.ReflectedRankReals
import YesMetaZFC.Model.Forcing.Collapse.ProductRegular
import YesMetaZFC.SetTheory.InnerModel.Relative.LarTruth
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail
open scoped YesMetaZFC.Tactic.Slim

/-! # 带谓词的单行吸收与返回

从同一条已冻结的前缀出发。极限腿运输配对名字，返回图与测试壳的
反坍塌复合，识别真实谓词在测试实数上的截口。最后只上传指定的一条断言。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

private theoremₛ lar_shell_upload_l {ω T α V d S P c R π : M.Domain} {m n}
    {φ : Formula 1 (n+2)} (hc : φ.FreeClosed) {v : Fin m → M.Domain}
    (test : Rf_hull_d hZF ω T (ab_test_queries_l (dr_lar_query_m φ) (dr_lar_query_closed_l hc)) v α V d S P c R π)
    (hw : M.IsOmega ω) (hω : M.mem ω P) {b Y U}
    (model : Smem_d I b Y U) (trans : M.TransitiveSet Y) (owned : M.mem Y P)
    (native : (smdl_structure_l I (R := U) model.1.2.1).Models ZF)
    {w A B : (smdl_structure_l I (R := U) model.1.2.1).Domain}
    (space : Baire_d (kp_pair_l (ZF.modelsKP native)) w B)
    (reals : Rb_reals_d P ω B.val) {A' B'} (au : Rd_entry_d A.val A' π) (bz : Rd_entry_d B.val B' π)
    {x : Fin n → (smdl_structure_l I (R := U) model.1.2.1).Domain}
    (truth : Dr_lar_truth_d A B φ x) : Dr_lar_truth_d A' B' φ (fun i => (x i).val) := by
  let N := smdl_structure_l I (R := U) model.1.2.1
  let L := smdl_structure_l I (R := R) test.model.1.2.1
  let e : N.Domain → L.Domain := fun a => ⟨a.val,test.transitive Y owned a.val a.property⟩
  have inj : Function.Injective e := fun _ _ eq => Subtype.ext (congrArg (fun z : L.Domain => z.val) eq)
  have full (a : N.Domain) (y : L.Domain) : L.mem y (e a) ↔ ∃ z, N.mem z a ∧ e z = y := by
    constructor
    · intro hy
      have old := (smem_member_l I test.model.1 test.model.2 y (e a)).mp hy
      let z : N.Domain := ⟨y.val,trans a.val a.property y.val old⟩
      exact ⟨z,(smem_member_l I model.1 model.2 z a).mpr old,Subtype.ext rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact (smem_member_l I test.model.1 test.model.2 (e z) (e a)).mpr
        ((smem_member_l I model.1 model.2 z a).mp hz)
  have ext := smem_ext_l I test.model.1 test.model.2 test.transitive hZF.1
  have sat := truth.formula_image_l (ZF.modelsKP native) ext e inj full (space.1.transitive (ZF.modelsKP native))
    (fun y hy => fn0_of_function_l (ZF.modelsKP native) ((space.2 y).mp hy)) (lar_baire_ne_l native space) hc
  let ρ : Env L (n+2) := ⟨Fin.cases (e A) (Fin.cases (e B) (fun i => e (x i))),fun _ => e B⟩
  let δ : Env M (n+2) := ⟨Fin.cases A' (Fin.cases B' (fun i => (x i).val)),fun _ => B'⟩
  have images : ∀ i, Rd_entry_d (ρ.bound i).val (δ.bound i) π := by
    refine Fin.cases au (Fin.cases bz fun i => ?_)
    have hx := (smem_member_l I model.1 model.2 (x i) B).mp (truth.1 i)
    exact test.real_fixed_l hZF hw hω (e (x i)).property ((reals _).mp hx).2
  have moved := (test.formula_l hZF hw (dr_lar_query_m φ) (dr_lar_query_closed_l hc)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl)))))
    ρ δ images).mp sat
  exact (dr_lar_query_sat_l (ZF.modelsKP hZF) hc δ).mp moved

/-- 指定行上的谓词参数由原返回图给出，其余行不需要另加记录字段。 -/
theoremₛ Ab_run_d.lar_row_l {ω T₀ β V₀ d₀ S₀ P c R π : M.Domain} {m n}
    {φ : Formula 1 (n+2)} (hc : φ.FreeClosed) {z : Fin m → M.Domain}
    (test : Rf_hull_d hZF ω T₀ (ab_test_queries_l (dr_lar_query_m φ) (dr_lar_query_closed_l hc))
      z β V₀ d₀ S₀ P c R π)
    (hw : M.IsOmega ω) (hω : M.mem ω P)
    {cY Y S : (smdl_structure_l I (R := R) test.model.1.2.1).Domain} {F}
    (run : Ab_run_d I P ω cY.val Y.val S.val F)
    {dY V W θ} (target : Smem_d I dY V W) (rank : V_d I θ V)
    (nativeV : (smdl_structure_l I (R := W) target.1.2.1).Models ZF)
    (yy : Rd_entry_d Y.val V π) (ss : Rd_entry_d S.val W π)
    {B₀ U₀ U₁ j} (baire : Baire_d I ω B₀) (sub : M.MemberSubset U₀ B₀)
    {i r} {v : Fin 26 → M.Domain} (ir : Rd_entry_d i r F) (vr : Rt_tuple_d v r)
    (source : M.mem U₁ (v 1)) (point : Rd_entry_d U₁ U₁ π) (image : Rd_entry_d (v 3) j π)
    (pred : Rd_entry_d U₁ U₀ j) (fj : M.IsSetFunction I j) :
    ∃ data : Ab_product_data_d I ω v,
    let N := smdl_structure_l I (R := v 2) data.model.1.2.1
    let hN := ZFC.models_zf_l (data.theory.native_l I hZF hw)
    let w : N.Domain := ⟨ω,data.inside.1⟩
    let a : N.Domain := ⟨v 4,data.inside.2.1⟩
    let p : N.Domain := ⟨v 5,data.inside.2.2.1⟩
    let t : N.Domain := ⟨v 6,data.inside.2.2.2.1⟩
    let b : N.Domain := ⟨v 8,data.inside.2.2.2.2.2.1⟩
    ∀ (s : N.Domain) (x : Fin n → M.Domain), Rp_lar_d hN w a p t ⟨U₁,source⟩ s →
      Rp_ready_d hN w a p t ⟨U₁,source⟩ →
      Fp_row_d hN (Subtype.val : N.Domain → M.Domain) w p t b s (fun q => M.mem q.val (v 11))
        (fp_pair_truth_m φ) x → Dr_lar_truth_d U₀ B₀ φ x := by
  let ω' : (smdl_structure_l I (R := R) test.model.1.2.1).Domain := ⟨ω,hω⟩
  haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,_,common,_⟩ := run.finish_l hZF test.model test.transitive (ω := ω') hw
  haveₛ⟨native,⟨Ω,hΩ⟩,B,ew₀,reals,θ₀,C,D,H₀,d,X,T,J,σ,A,Q,U,H,_,ctx,filter,lim,
    generic,members,_,_,_,_,_,jensen,_⟩ := common
  change Ω = ω at ew₀
  subst Ω
  have frame := (run.queues i r v ir vr).frame
  have data : Ab_product_data_d I ω v :=
    ⟨frame.model,frame.theory,frame.transitive,
      ⟨frame.inside.1,frame.inside.2.1,frame.inside.2.2.1,frame.inside.2.2.2.1,
        frame.inside.2.2.2.2.1,frame.inside.2.2.2.2.2.1,frame.inside.2.2.2.2.2.2.1⟩,frame.kernel⟩
  refine ⟨data,?_⟩
  dsimp only
  let N := smdl_structure_l I (R := v 2) data.model.1.2.1
  let M₀ := smdl_structure_l I (R := S.val) run.target.1.2.1
  let L := smdl_structure_l I (R := T) lim.model.1.2.1
  have hN := ZFC.models_zf_l (data.theory.native_l I hZF hw)
  have hL := ZFC.models_zf_l (lim.theory.native_l I hZF hw)
  let w : N.Domain := ⟨ω,data.inside.1⟩
  let a : N.Domain := ⟨v 4,data.inside.2.1⟩
  let p : N.Domain := ⟨v 5,data.inside.2.2.1⟩
  let t : N.Domain := ⟨v 6,data.inside.2.2.2.1⟩
  let m₀ : N.Domain := ⟨v 7,data.inside.2.2.2.2.1⟩
  let b : N.Domain := ⟨v 8,data.inside.2.2.2.2.2.1⟩
  let s : N.Domain := ⟨v 9,data.inside.2.2.2.2.2.2⟩
  let u : N.Domain := ⟨U₁,source⟩
  let G : L.Domain → Prop := fun q => M.mem q.val H
  haveₛ⟨clock,alphabet,product,stage⟩ := (ab_kernel_read_l I data.model data.transitive hN w a p t m₀ b s).mp data.kernel
  have hm : N.mem m₀ w := (data.model.2 m₀.val w.val).mpr ⟨m₀.property,w.property,frame.index⟩
  haveₛ⟨W₁,fa⟩ := ab_seq_fn_to_l hN alphabet.function alphabet.domain
  haveₛ⟨q,iq⟩ := (lim.domain i).mp (run.function.bound_l ir).1
  haveₛ⟨leg,square,pQ,tU⟩ := lim.rows i r v q ir vr iq
  haveₛ⟨e,elem,values,ew,ep,et,fixed⟩ := ab_leg_proj_l hZF hw data.transitive lim.transitive
    data.model lim.model data.inside.1 lim.inside.1 leg p t pQ tU
  have accept (q : N.Domain) (hq : M.mem q.val (v 11)) : G (e q) :=
    lim.condition_l hZF run ctx filter members ir vr iq hq (values q)
  have g : Generic_d L (e p) (e t) (e p) G :=
    ep.symm ▸ et.symm ▸ ((lim.model.generic_code_l I hZF.1 lim.transitive (ZF.modelsKP hL)
      ⟨Q,lim.inside.2.2.1⟩ ⟨U,lim.inside.2.2.2⟩ ⟨Q,lim.inside.2.2.1⟩ H).mp generic).2
  have product' : Fp_product_d hL (e w) ⟨A,lim.inside.2.1⟩ (e p) (e t) := ew ▸ ep ▸ et ▸ lim.product
  let E := extension_l L hL (e p) (e t) (e p) G
  have pack : ∃ r' : L.Domain, ∃ Z : E.Domain, ∃ Ω : M₀.Domain,
      Baire_d (kp_pair_l (ZF.modelsKP native)) Ω B ∧
      Rp_name_d hL (e w) ⟨A,lim.inside.2.1⟩ (e p) r' ∧ Qval_d L (e p) (e t) (e p) G r' Z ∧
      ∃ f : E.Domain → M.Domain, Function.Injective f ∧
        (∀ a y, M.mem y (f a) ↔ ∃ b, E.mem b a ∧ f b = y) ∧
        (∀ a z, Gval_d L (e p) (e t) (e p) G a z → f z = a.val) ∧ f Z = B.val ∧
        ∀ ξ, E.IsOrdinal ξ → ∃ α : M₀.Domain, M₀.IsOrdinal α ∧ f ξ = α.val := by
    dsimp only [E]
    rw [ep,et,ew]
    obtain ⟨r',Z,_,_,nr,vZ,_,seed,f,fi,ff,base,realSet,_,layers,_⟩ := jensen
    refine ⟨r',Z,⟨ω,hΩ⟩,seed.1,nr,vZ,f,fi,ff,base,realSet,?_⟩
    intro ξ hξ
    obtain ⟨α,_,_,oa,_,eq,_⟩ := layers ξ hξ
    exact ⟨α,oa,eq⟩
  obtain ⟨r',Z,Ω,space,nr,vZ,f,fi,ff,base,realSet,ordinals⟩ := pack
  -- 原谓词在该行的返回像已属于共同模型。与测试壳的反坍塌复合后返回真实谓词。
  obtain ⟨U',hU',old⟩ := frame.returns.1.1.2.2 U₁ source
  let u' : M₀.Domain := ⟨U',hU'⟩
  have uU : Rd_entry_d U' U₀ π := by
    chaseₛ [test.map.1, test.transitive Y.val Y.property U' hU'] at U' as ⟨z,_,edge⟩
    have on := (test.map.entry_l hZF hw test.transitive (v_transitive_l I test.rank)
      test.model test.target point edge image).mp old
    have eg : z = U₀ := fj.2 U₁ _ _ on pred
    exact eg ▸ edge
  obtain ⟨χ,uncollapse,cut⟩ := test.restrict_l hZF hw hω run.target.1 target.1 yy ss
  obtain ⟨η,ret,compose⟩ := it_comp_elementary_l hZF lim.returns uncollapse
  obtain ⟨l,pl,rl⟩ := ret.project_l I hZF hw lim.model.1 target.1
  have step : Rd_entry_d (e u).val U' σ := by
    obtain ⟨z,uz,zu⟩ := (square.2 _ _).mp old
    exact (leg.1.1.1.2 _ _ _ uz (values u)) ▸ zu
  have targetU : (l (e u)).val = U₀ := ret.1.1.1.2 _ _ _ (rl _) ((compose.2 _ _).mpr
    ⟨_,step,(cut.2 _ _).mpr ⟨hU',uU⟩⟩)
  obtain ⟨B',bb,complete⟩ := test.real_image_l hZF hw hω (test.transitive Y.val Y.property B.val B.property) reals
  have eqB := baire_unique_l I hZF.1 complete baire
  subst B'
  have trace := test.pred_trace_l hZF hw hω uU bb reals sub
  intro k x name ready truth
  have prod := fp_product_image_l hN hL e elem product
  have named : Rp_lar_d hL (e w) (e a) (e p) (e t) (e u) (e k) := by
    transferₛ from name via elem using [hN,hL] reading rp_lar_sat_l
  obtain ⟨r₁,α,nr₁,na,Z₁,D₁,K,vb,va,vk,pair,_⟩ := named.value_l hL prod g
  have er := (nr₁.rebase_l hL prod product').unique_l hL nr
  subst r₁
  have ez := qval_unique_l vb vZ
  subst Z₁
  obtain ⟨y,images,moved⟩ := truth.transfer_l hN hL (ZF.modelsKP hZF) e elem Subtype.val
    (fun _ _ eq => Subtype.ext eq) (smem_full_l I data.model data.transitive) Subtype.val
    (name.sym_l hN clock product) clock fa product stage hm g accept (congrArg Subtype.val ew) fixed
    vk f fi ff base (fp_pair_truth_closed_l hc)
  have hE := preserves_zf_l (prod.order_l hL) hL g
  have read := (fp_pair_truth_l (ZF.modelsKP hE) hc pair y).mp moved
  have real (s) (hs : M.mem s (f Z)) : Fn0_d (e w).val (e w).val s :=
    (congrArg Subtype.val ew).symm ▸ ((reals s).mp (realSet ▸ hs)).2
  have clock' : L.IsOmega (e w) := ew.symm ▸ lim.clock
  have eω : (e w).val = ω := congrArg Subtype.val ew
  have active := (rp_ready_image_l hN hL e elem).mp ready
  have decide := active r' nr₁
  have eqA : f D₁ = U' := hZF.1.eq_of_same_members _ _ fun z => by
    have aligned := ap_background_image_l hZF lim.model lim.transitive target rank hL nativeV
      (eω.symm ▸ hw) (by rw [eω]; exact ret) l pl rl hL decide clock' (prod.order_l hL)
      nr.name na id (fun _ _ _ => Iff.rfl) (fun a b => ⟨fun h => ⟨b,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩)
      H g (fun _ => Iff.rfl) vb va f fi ff base real z
    rw [realSet,targetU] at aligned
    exact aligned.trans (trace z).symm
  letₛ w' := ⟪ωₛ[E]⟫ with cw
  obtain ⟨z,hz⟩ := lar_baire_ne_l native space
  have ne : ∃ y, E.mem y Z := by
    have hz' := (smem_member_l I run.target.1 run.target.2 z B).mp hz
    obtain ⟨y,hy,_⟩ := (ff Z z.val).mp (realSet.symm ▸ hz')
    exact ⟨y,hy⟩
  have functions y (hy : E.mem y Z) : Fn0_d w' w' y := by
    have omega := image_omega_kp_l f fi ff hE (ZF.modelsKP hZF) cw
    have fh := real (f y) ((ff Z _).mpr ⟨y,hy,rfl⟩)
    have eq := omega.eq_l hZF.1 (eω.symm ▸ hw)
    rw [← eq] at fh
    transferₛ from fh via [delta0_image_l f fi ff] using [hE.1,hZF.1] reading fn0_sat_l
  obtain ⟨v',ev,oldTruth⟩ := read.common_l hE native hZF f fi ff Subtype.val
    (fun _ _ eq => Subtype.ext eq) (smem_full_l I run.target run.transitive)
    cw functions ne space (U := u') eqA realSet ordinals hc
  have final := lar_shell_upload_l hZF hc test hw hω run.target run.transitive Y.property native
    space reals (A := u') uU bb oldTruth
  have coords : (fun i => (v' i).val) = x := funext fun i => (ev i).trans (images i)
  exact coords ▸ final

end YesMetaZFC.SetTheory.LargeCardinal
