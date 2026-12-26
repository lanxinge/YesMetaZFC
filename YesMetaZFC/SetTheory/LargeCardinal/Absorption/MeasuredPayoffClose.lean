import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.TwinTreeOutward
import YesMetaZFC.Model.SetTheory.Reflection.ReflectedSeed
import YesMetaZFC.SetTheory.InnerModel.Relative.PayoffImage
import YesMetaZFC.SetTheory.InnerModel.Relative.TruthImage

/-! # 原真实返回秩层排除最小坏代码的一阶形式 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}}

private noncomputable def nm_payoff_slot_l (i : Fin 12) : Fin 12 :=
  [3,4,5,6,7,8,9,10,11,2,1,0].get i

/-- 固定原乘积、实数名字和初始段，量化全部最小坏代码及其检查名字。 -/
noncomputable def nm_payoff_safe_m (φ : Formula 1 4) : Formula 1 9 :=
  .forallE (.forallE (.forallE (.neg ((qs_source_m (.minimum φ)).rename nm_payoff_slot_l))))

theoremₛ nm_payoff_safe_closed_l {φ} (hc : φ.FreeClosed) : (nm_payoff_safe_m φ).FreeClosed := by
  dsimp only [nm_payoff_safe_m, Definitional.Formula.FreeClosed]
  exact (Definitional.Formula.freeClosed_rename ..).mpr (qs_source_closed_l (φ := .minimum φ) hc)

noncomputable def nm_payoff_env_l (ρ : Env M 9) (q a b : M.Domain) : Env M 12 :=
  (((ρ.push q).push a).push b).reindex nm_payoff_slot_l

theoremₛ nm_payoff_safe_sat_l (hZF : M.Models ZF) .. (hc) (ρ : Env M 9) :
    Formula.satisfies ρ (nm_payoff_safe_m φ) ↔ ∀ q a b, ¬ Qs_source_d hZF (.minimum φ) (nm_payoff_env_l ρ q a b) := by
  simp only [nm_payoff_safe_m,Formula.satisfies_forall_iff,Formula.satisfies_neg_iff,Formula.satisfies_rename,nm_payoff_env_l,
    qs_source_sat_l hZF (φ := .minimum φ) hc]

private theoremₛ nm_min_forces_swap_l {N : Structure.{u}} (ext : Extensional N) {φ : Formula 1 4}
    (hc) (η : Env N 12) (f₁ f₂ : FreeVarId → N.Domain)
    (h : Forces_d N (η.bound 2) (η.bound 3) (η.bound 2) (dm_min_m φ)
      ⟨fun i => [η.bound 5,η.bound 10,η.bound 11].get i,f₁⟩ (η.bound 7)) :
    Forces_d N (η.bound 2) (η.bound 3) (η.bound 2) (dm_min_m φ)
      ⟨fun i => [η.bound 5,η.bound 10,η.bound 11].get i,f₂⟩ (η.bound 7) :=
  (forces_env_l (B := η.bound 2) (R := η.bound 3) (z := η.bound 2)
    ext (dm_min_m φ) (dm_min_closed_l hc)
    ⟨fun i => [η.bound 5,η.bound 10,η.bound 11].get i,f₁⟩
    ⟨fun i => [η.bound 5,η.bound 10,η.bound 11].get i,f₂⟩ (fun _ => rfl) (η.bound 7)).mp h

variable (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在原真实秩层逐个排除顶条件见证，得到可以沿整个尾图搬运的单个公式。 -/
theoremₛ nm_payoff_safe_rank_l .. (hc) {c X R θ α Vα}
    (src : Smem_d I c X R) (rank : V_d I θ X)
    (ρ : Env (smdl_structure_l I (R := R) src.1.2.1) 9)
    (hw : M.IsOmega (ρ.bound 0).val) (cert : Zc_model_d I (ρ.bound 0).val c X R)
    (hK : M.IsUncountableCardinal I (ρ.bound 0).val (ρ.bound 8).val)
    (seq : Wd_sequence_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (cert.native_l I Z hw)))) (ρ.bound 0) (ρ.bound 1))
    {U : (smdl_structure_l I (R := R) src.1.2.1).Domain}
    (name : Rp_lar_d (ZFC.models_zf_l (cert.native_l I Z hw))
      (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) U (ρ.bound 5))
    {B τ} (top : Ds_baire_top_d I (ρ.bound 0).val B τ) (ub : Ub_top_d Z (ρ.bound 0).val B τ U.val)
    (hα : Woodin_d I α) (rankα : V_d I α Vα) (inside : M.mem (ρ.bound 0).val Vα)
    (bound : M.MemberSubset α (ρ.bound 8).val) :
    Formula.satisfies ρ (nm_payoff_safe_m φ) := by
  let native := ZFC.models_zf_l (cert.native_l I Z hw)
  apply (nm_payoff_safe_sat_l native hc ρ).mpr
  intro q sa sq data
  exact qs_no_minimum_l hZFC hc src (v_transitive_l I rank) rank (ρ.bound 0) hw cert
    (A₀ := ρ.bound 1) (P := ρ.bound 2) (V := ρ.bound 3) (W₀ := ρ.bound 4) (σ := ρ.bound 5)
    (a₀ := ρ.bound 6) (o := ρ.bound 7) (κ := ρ.bound 8) (q₀ := q) (sa := sa) (sq := sq) data.function
    data.product name top ub data.real data.empty data.alphabet hK data.a_check data.q_check
    (nm_min_forces_swap_l native.1 hc (nm_payoff_env_l ρ q sa sq) _ _ data.minimum) seq hα rankα inside bound

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u
variable {N : Structure.{u}}

/-- 已搬到尾模型的同一排除句直接约束其泛型扩张里的实际派生收益。 -/
theoremₛ nm_payoff_derived_l (native : N.Models ZF) {φ : Formula 1 4} (hc : φ.FreeClosed)
    (ρ : Env N 9) (safe : Formula.satisfies ρ (nm_payoff_safe_m φ))
    (clock : N.IsOmega (ρ.bound 0))
    (fa : N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP native)) (ρ.bound 1) (ρ.bound 0) (ρ.bound 4))
    (product : Fp_product_d native (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3))
    {U r} (name : Rp_lar_d native (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) U (ρ.bound 5))
    (nr : Rp_name_d native (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) r)
    (binary : Bc_binary_d (ρ.bound 0) (ρ.bound 6)) (empty : ∀ x, ¬ N.mem x (ρ.bound 7))
    (first : Entry_d N (ρ.bound 7) (ρ.bound 8) (ρ.bound 1))
    {H : N.Domain → Prop} (generic : Generic_d N (ρ.bound 2) (ρ.bound 3) (ρ.bound 2) H)
    {W Z K S : (extension_l N native (ρ.bound 2) (ρ.bound 3) (ρ.bound 2) H).Domain}
    (value : Qval_d N (ρ.bound 2) (ρ.bound 3) (ρ.bound 2) H r Z)
    (vk : Qval_d N (ρ.bound 2) (ρ.bound 3) (ρ.bound 2) H (ρ.bound 5) K)
    (pair : KPair_d (extension_l N native (ρ.bound 2) (ρ.bound 3) (ρ.bound 2) H) K W Z)
    (sub : (extension_l N native (ρ.bound 2) (ρ.bound 3) (ρ.bound 2) H).MemberSubset W Z)
    (tc : Lar_tc_d W Z S) :
    let E := extension_l N native (ρ.bound 2) (ρ.bound 3) (ρ.bound 2) H
    let hE := preserves_zf_l (product.order_l native) native generic
    let D := Relative.la_model_l S (ZF.models_kpi_l hE)
    let hD := Relative.la_model_zf_l S hE tc.1
    let I := kp_pair_l (ZF.modelsKP hD)
    ∃ k : N.Domain → E.Domain, (∀ x, Gval_d N (ρ.bound 2) (ρ.bound 3) (ρ.bound 2) H x (k x)) ∧
      ∃ w u b s T a : D.Domain, w.val = k (ρ.bound 0) ∧ u.val = W ∧ b.val = Z ∧ s.val = S ∧ a.val = k (ρ.bound 6) ∧
        Lar_seed_d hD w u b s ∧ Fseq_space_d I w w T ∧
        ∀ q A, Jp_d I φ s b a q A → Det_d I w b T A := by
  let E := extension_l N native (ρ.bound 2) (ρ.bound 3) (ρ.bound 2) H
  let hE := fillₛ preserves_zf_l via [product.order_l native]
  let D := Relative.la_model_l (M := E) S (ZF.models_kpi_l hE)
  let hD := Relative.la_model_zf_l (M := E) S hE tc.1
  let I := kp_pair_l (ZF.modelsKP hD)
  have sym := name.sym_l native clock product
  obtain ⟨k,ground,omega,reals⟩ := nr.lar_no_new_reals_l native clock fa product generic value sym vk pair sub
  obtain ⟨w,u,b,s,ew,eu,eb,es,seed,_⟩ := lar_self_l hE omega tc (reals S tc)
  haveₛ⟨T,finite⟩ := ZF.fseq_space_exists_l I hD seed.1.1 w
  have ha := nr.ground_real_l native clock fa product generic k ground value binary.1
  let a : D.Domain := ⟨k (ρ.bound 6),Relative.la_transitive_l (M := E) S (ZF.models_kpi_l hE) tc.1 b.property (eb.symm ▸ ha)⟩
  have real : D.mem a b := by
    change E.mem (k (ρ.bound 6)) b.val
    exact eb.symm ▸ ha
  refine_pack ⟨k,ground,w,u,b,s,T,a,ew,eu,eb,es,rfl,seed,finite,?_⟩
  intro q A jp
  apply Classical.byContradiction
  intro no
  haveₛ⟨x,min⟩ := jp_min_l hD (φ := φ) (ω := w) (S := s) (B := b) (T := T) (a := a) (c := q)
    hc ⟨A,jp,no⟩
  have bad : Dm_min_d hE φ K (k (ρ.bound 6)) x.val :=
    ⟨W,Z,pair,sub,S,tc,u,b,a,x,eu,eb,rfl,rfl,real,w,s,T,seed.1,seed.2,finite,min⟩
  haveₛ⟨q₀,o,sa,sq,_,eo,ca,cq,_,forced,_⟩ := sym.minimum_top_l native hc clock fa.1 product generic k ground vk bad
  have eq := native.1.eq_of_same_members o (ρ.bound 7) (fun x => iff_of_false (eo x) (empty x))
  subst o
  exact (nm_payoff_safe_sat_l native hc ρ).mp safe q₀ sa sq
    ⟨fa,product,⟨U,name⟩,binary.1,empty,⟨_,first⟩,ca,cq,
      nm_min_forces_swap_l native.1 hc (nm_payoff_env_l ρ q₀ sa sq) _ _ forced⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! # 在越界的正规迭代末模型中识别原反例收益 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 测试壳内的反例在越界的末模型中具有相同种子、同一层号和同一实数参数。
把末模型的实际胜策经规范编号传回，排除原反例。 -/
theoremₛ nm_payoff_close_l {Ω P γ ℓ c X R H₀} {y : Fin 18 → M.Domain} {U₂}
    (hw : M.IsOmega Ω) (tp : M.TransitiveSet P) (owned : ∀ j, M.mem (y j) P) (ey : y 0 = Ω)
    (height : Oh_bound_d P γ) (γℓ : M.mem γ ℓ) (high : M.MemberSubset ℓ X) (ol : M.IsOrdinal ℓ)
    (seed₀ : Lar_tc_d U₂ (y 2) (y 1)) (finite : Fseq_space_d I Ω Ω (y 3))
    (data : Jp_counter_d lr_payoff_m U₂ y) (number : Gs_number_d I Ω (y 3) (y 7))
    (no : ¬ Gs_det_d Ω (y 2) (y 3) (y 7) (y 8) (y 6))
    (model : Smem_d I c X R) (tx : M.TransitiveSet X)
    (native : (smdl_structure_l I (R := R) model.1.2.1).Models ZF)
    {d L T b V W κ η} (src : Smem_d I d L T) (tl : M.TransitiveSet L)
    (old : (smdl_structure_l I (R := T) src.1.2.1).Models ZF)
    (tgt : Smem_d I b V W) (rank : V_d I κ V)
    (target : (smdl_structure_l I (R := W) tgt.1.2.1).Models ZF)
    (ret : Smap_d I Ω d b L V η)
    (l : (smdl_structure_l I (R := T) src.1.2.1).Domain → (smdl_structure_l I (R := W) tgt.1.2.1).Domain)
    (pl : Pe_d l) (rl : ∀ a, Rd_entry_d a.val (l a).val η)
    (j : (smdl_structure_l I (R := T) src.1.2.1).Domain → (smdl_structure_l I (R := R) model.1.2.1).Domain)
    (pj : Pe_d j) (fix : ∀ a, (j a).val = a.val)
    (ν : Env (smdl_structure_l I (R := T) src.1.2.1) 9)
    {U₀ : (smdl_structure_l I (R := T) src.1.2.1).Domain}
    (name : Rp_lar_d old (ν.bound 0) (ν.bound 1) (ν.bound 2) (ν.bound 3) U₀ (ν.bound 5))
    (prod : Fp_product_d old (ν.bound 0) (ν.bound 1) (ν.bound 2) (ν.bound 3))
    (clock₀ : (smdl_structure_l I (R := T) src.1.2.1).IsOmega (ν.bound 0))
    {B₀ τ} (top : Ds_baire_top_d I Ω B₀ τ) (ub : Ub_top_d Z Ω B₀ τ (l U₀).val)
    (trace : ∀ x, M.mem x U₂ ↔ M.mem x (y 2) ∧ M.mem x (l U₀).val) :
    let N := smdl_structure_l I (R := R) model.1.2.1
    let ρ := image_env_l j ν
    (ρ.bound 0).val = Ω → (ρ.bound 6).val = y 4 →
    N.IsOmega (ρ.bound 0) → Formula.satisfies ρ (nm_payoff_safe_m lr_payoff_m) →
    N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP native)) (ρ.bound 1) (ρ.bound 0) (ρ.bound 4) →
    Fp_product_d native (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) →
    Bc_binary_d (ρ.bound 0) (ρ.bound 6) → (∀ x, ¬ N.mem x (ρ.bound 7)) →
    Entry_d N (ρ.bound 7) (ρ.bound 8) (ρ.bound 1) →
    Gset_d (ρ.bound 2).val (ρ.bound 3).val (ρ.bound 2).val X H₀ →
    (∀ r, Rp_bg_d Z model native (ρ.bound 0) (ρ.bound 1) (ρ.bound 3) H₀ r ↔ M.mem r (y 2)) → False := by
  dsimp only
  intro ew ea clock safe fa product binary empty first generic same
  let O := smdl_structure_l I (R := T) src.1.2.1
  let N := smdl_structure_l I (R := R) model.1.2.1
  let ρ := image_env_l j ν
  let w := ρ.bound 0
  let Q := ρ.bound 2
  let U := ρ.bound 3
  let H : N.Domain → Prop := fun p => M.mem p.val H₀
  have g : Generic_d N Q U Q H := ((model.generic_code_l I Z.1 tx (ZF.modelsKP native) Q U Q H₀).mp generic).2
  let E := extension_l N native Q U Q H
  have hE := preserves_zf_l (product.order_l native) native g
  have named : Rp_lar_d native (ρ.bound 0) (ρ.bound 1) Q U (j U₀) (ρ.bound 5) := by
    transferₛ from name via pj using [old,native] reading rp_lar_sat_l
  obtain ⟨r,α,nr,na,key⟩ := name
  have realName : Rp_name_d native (ρ.bound 0) (ρ.bound 1) Q (j r) := rp_name_image_l old native j pj nr
  have predName : Ap_name_d (ρ.bound 0) (j U₀) Q U (j r) (j α) := by
    transferₛ from na via pj using [old.1,native.1] reading ap_name_sat_l
  have key' : Nkpair_d N Q (j α) (j r) (ρ.bound 5) := by
    transferₛ from key via pj using [old.1,native.1] reading nkpair_sat_l
  obtain ⟨B,value,members⟩ := realName.value_l native clock fa product g
  obtain ⟨D₁,va⟩ := name_value_l (R := U) (z := Q) (U := H) predName.1
  obtain ⟨K,vk⟩ := name_value_l (R := U) (z := Q) (U := H) (named.sym_l native clock product).name
  have pair := nkpair_val_l (product.order_l native) native g key' va value vk
  have sub := predName.subset_l native (product.order_l native) g value va
  obtain ⟨S,tc⟩ := lar_tc_exists_l hE D₁ B
  let D := la_model_l S (ZF.models_kpi_l hE)
  have hD := la_model_zf_l S hE tc.1
  obtain ⟨k,ground,w',u',b',s,T',a,ww,_,bb,ss,aa,seed,finite',determined⟩ :=
    nm_payoff_derived_l native lr_payoff_closed_l ρ safe clock fa product named realName binary empty first
      g value vk pair sub tc
  haveₛ⟨_,f,_,_,fi,ff,fixed,_⟩ := bg_extension_l Z model tx native (product.order_l native) generic
  have fw : f (k w) = Ω := (fixed w (k w) (ground w)).trans ew
  have realSet : f B = y 2 := Z.1.eq_of_same_members _ _ (fun r =>
    (realName.background_image_l Z model tx native clock fa product generic value f fi ff fixed r).trans (same r))
  have functions t (ht : E.mem t B) : Fn0_d (k w) (k w) t :=
    ((members t).mp ht).function_l native clock fa product g k ground
  have wt : E.TransitiveSet (k w) := fun u hu v hv => (image_member_l f fi ff).mp
    (fw.symm ▸ hw.transitive (ZF.modelsKP Z) (f u) (fw ▸ (image_member_l f fi ff).mpr hu)
      (f v) ((image_member_l f fi ff).mpr hv))
  have ha := realName.ground_real_l native clock fa product g k ground value binary.1
  have full (a : O.Domain) (x : N.Domain) : N.mem x (j a) ↔ ∃ t, O.mem t a ∧ j t = x := by
    constructor
    · intro hx
      have mem := (smem_member_l I model.1 model.2 x (j a)).mp hx
      obtain ⟨v,hv,eq⟩ := (smem_full_l I src tl a x.val).mp (fix a ▸ mem)
      exact ⟨v,hv,Subtype.ext ((fix v).trans eq)⟩
    · rintro ⟨v,hv,rfl⟩
      exact (em_member_l j pj v a).mp hv
  have ew₀ : (ν.bound 0).val = Ω := (fix _).symm.trans ew
  have real (x) (hx : M.mem x (f B)) : Fn0_d (ν.bound 0).val (ν.bound 0).val x := by
    obtain ⟨z,hz,rfl⟩ := (ff B x).mp hx
    rw [ew₀,← fw]
    transferₛ from (functions z hz) via [delta0_image_l f fi ff] using [hE.1,Z.1] reading fn0_sat_l
  have targetClock : (smdl_structure_l I (R := W) tgt.1.2.1).IsOmega (l (ν.bound 0)) := by
    transferₛ from clock₀ via pl reading Formula.satisfies_isOmega_iff
  have ewV := (ap_omega_l Z src tl tgt rank (ew₀.symm ▸ hw) (by rw [ew₀]; exact ret) l rl).trans ew₀
  have dec := ub_rank_decide_l Z top ub tgt rank target ewV rfl targetClock
    (em_order_l old.1 target.1 l pl (prod.order_l old))
  have ready : Ap_ready_d (ν.bound 0) U₀ (ν.bound 2) (ν.bound 3) r := by
    have moved : Ap_ready_d (l (ν.bound 0)) (l U₀) (l (ν.bound 2)) (l (ν.bound 3)) (l r) := dec.ready_l
    transferₛ from moved via pl using [old.1,target.1] reading ap_ready_sat_l
  have sameA : f D₁ = U₂ := Z.1.eq_of_same_members _ _ fun x => by
    have aligned := ap_background_image_l Z src tl tgt rank old target (ew₀.symm ▸ hw)
      (by rw [ew₀]; exact ret) l pl rl native ready clock₀ (prod.order_l old)
      nr.name na j pj full H₀ g (fun p => by change _ ↔ M.mem (j p).val H₀; rw [fix])
      value va f fi ff (fun p z h => (fixed (j p) z h).trans (fix p)) real x
    rw [realSet] at aligned
    exact aligned.trans (trace x).symm
  have seedImage := tc.image_l (ZF.modelsKP hE) Z.1 f fi ff wt functions ⟨k (ρ.bound 6),ha⟩ sub
  rw [sameA,realSet] at seedImage
  have seedEq : f S = y 1 := lar_tc_unique_l Z.1 seedImage seed₀
  let e : D.Domain → M.Domain := fun t => f t.val
  have ei : Function.Injective e := fun _ _ eq => Subtype.ext (fi eq)
  have ef t x : M.mem x (e t) ↔ ∃ u, D.mem u t ∧ e u = x := (ff t.val x).trans
    ⟨fun ⟨u,hu,ux⟩ => ⟨⟨u,la_transitive_l S (ZF.models_kpi_l hE) tc.1 t.property hu⟩,hu,ux⟩,
     fun ⟨u,hu,ux⟩ => ⟨u.val,hu,ux⟩⟩
  have eω : e w' = Ω := (congrArg f ww).trans fw
  have eb : e b' = y 2 := (congrArg f bb).trans realSet
  have es : e s = y 1 := (congrArg f ss).trans seedEq
  have ep : e a = y 4 := (congrArg f aa).trans ((fillₛ fixed .. (ground (ρ.bound 6))).trans ea)
  have lift {α : M.Domain} (hα : M.mem α P) (oα : M.IsOrdinal α) :
      ∃ t : D.Domain, D.IsOrdinal t ∧ e t = α := by
    let u : N.Domain := ⟨α,by balance [high, ol.transitive, height.bound]⟩
    have fu : f (k u) = α := fixed u (k u) (ground u)
    have ou : E.IsOrdinal (k u) :=
      (image_ordinal_kp_iff_l f fi ff (ZF.modelsKP hE) (ZF.modelsKP Z)).mpr (fu.symm ▸ oα)
    let t : D.Domain := ⟨k u,la_ordinal_l S (ZF.models_kpi_l hE) tc.1 ou⟩
    have ot : D.IsOrdinal t := by
      transferₛ from ou via [delta0_image_l (M := D) (N := E) Subtype.val
        (fun _ _ e => Subtype.ext e) (la_full_l S (ZF.models_kpi_l hE) tc.1)]
    exact ⟨t,ot,fu⟩
  haveₛ⟨square, cert₀, _, _, ⟨p,hp,α,hα,q,hq,V,hV,pair,pc,αV,hS,hB,hparam,hindex,define⟩, _, _⟩ := data.check
  have code := ((square.codes_l Z α q (y 5)).mpr ⟨p,hp,pair,pc⟩).1
  have layer : Ja_d (y 1) α V := ⟨square.1.mem hα,(rc_value_sat_l Z.1 ..).mpr (cert₀.value_l αV)⟩
  haveₛ⟨α',oα,eα⟩ := lift (tp (y 11) (owned 11) α hα) (square.1.mem hα)
  haveₛ⟨q',oq,eq⟩ := lift (tp (y 11) (owned 11) q hq) (square.1.mem hq)
  haveₛ⟨c',A',present,_,eA⟩ := jp_pull_l hD Z e ei ef lr_payoff_closed_l oα oq
    (eα ▸ eq ▸ code) (es ▸ eα ▸ layer) (es.symm ▸ hS) (eb.symm ▸ hB) (ep.symm ▸ hparam) (eq.symm ▸ hindex)
    (es ▸ eb ▸ ep ▸ eq ▸ define)
  have parity : Gs_parity_d Ω (y 8) := ey ▸ data.base.2.2
  have win := det_canonical_image_l hD Z e ei ef seed.1 finite' (eω.symm ▸ hw)
    (eω.symm ▸ finite) (eω.symm ▸ number) (eω.symm ▸ parity) (determined c' A' present)
  exact no (eω ▸ eb ▸ eA ▸ win)

end YesMetaZFC.SetTheory.LargeCardinal
