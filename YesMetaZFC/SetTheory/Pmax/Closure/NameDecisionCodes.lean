import YesMetaZFC.Model.Forcing.Distributive.NoNewReals
import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.SetTheory.Pmax.Parameter.HCNativeCollapse
import YesMetaZFC.SetTheory.Pmax.Parameter.HCLR
import YesMetaZFC.SetTheory.HereditaryPairBound

section _merged_0_NameDecisions
/-! # 实际序数子集名称的双侧决定关系 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

variable (s : Bool) (hE : Extensional M) in
private set_predicate Co_name_bit_d / co_name_bit_m (B R z t α p) in M using s, hE :=
  ⟪¬ Formula.satisfies_extensionalEq_iff_eq(p,z) ∧ ∃ a, check_sat_l(p,α,a) ∧
    (if s then mem_force_sat_l(B,R,z,p,a,t)
      else ∀ r, below_sat_l(B,R,z,r,p) → ¬ mem_force_sat_l(B,R,z,r,a,t))⟫

/-- 两张实际名称决定图在每个旧序数上的稠密性及真值。 -/
structure Co_name_tables_d (Z : M.Models ZF) (B R z t κ V W : M.Domain) : Prop where
  yes_bound : ∀ p α, Rd_entry_d p α V → M.mem p B ∧ M.mem α κ
  no_bound : ∀ p α, Rd_entry_d p α W → M.mem p B ∧ M.mem α κ
  dense : ∀ α, M.mem α κ → ∀ p, Dense_d M B R z (fun q => Rd_entry_d q α V ∨ Rd_entry_d q α W) p
  lower : ∀ α p q, Below_d M B R z q p →
    (Rd_entry_d p α V → Rd_entry_d q α V) ∧ (Rd_entry_d p α W → Rd_entry_d q α W)
  disjoint : ∀ p α, Rd_entry_d p α V → ¬ Rd_entry_d p α W
  value : ∀ (G : M.Domain → Prop), Generic_d M B R z G →
    ∀ (x a : (extension_l M Z B R z G).Domain) α,
      Qval_d M B R z G t x → Gval_d M B R z G α a → M.mem α κ →
      ((extension_l M Z B R z G).mem a x ↔ ∃ p, G p ∧ Rd_entry_d p α V) ∧
      (¬ (extension_l M Z B R z G).mem a x ↔ ∃ p, G p ∧ Rd_entry_d p α W)

/-- 两张地面图同时刻画正、负决定。规范名用当前条件作系数，故任意原偏序均可直接读取。 -/
theorem co_name_decisions_l (Z : M.Models ZF) {B R z t κ : M.Domain}
    (ord : Cond_order_d M B R z) (name : Name_d M B t) :
    ∃ V W, Co_name_tables_d Z B R z t κ V W := by
  classical
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  have table (s : Bool) : ∃ U, ∀ p α, Rd_entry_d p α U ↔
      M.mem p B ∧ M.mem α κ ∧ Co_name_bit_d s B R z t α p := by
    obtain_dep ⟨D,prod⟩ := ZF.exists_cartesianProduct Z I B κ
    let ρ : Env M 4 := ⟨fun i => [t,z,R,B].get i,fun _ => B⟩
    let φ : UnarySchema 4 := {
      code := closedₛ .existsE (.existsE (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
        (co_name_bit_m s (.bound 6) (.bound 5) (.bound 4) (.bound 3) .newest (.bound 1)))) }
    have sat a : φ.denote ρ a ↔ ∃ p α, KPair_d M a p α ∧ Co_name_bit_d s B R z t α p := by
      simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
        kpair0_sat_l Z.1,co_name_bit_sat_l s Z.1]
      rfl
    obtain_dep ⟨U,read⟩ := ZF.separation_exists_d Z φ ρ D
    refine ⟨U,fun p α => ⟨?_,?_⟩⟩
    · rintro ⟨a,code,aU⟩
      obtain_dep ⟨aD,ok⟩ := (read a).mp aU
      obtain_dep ⟨p',pB,α',ακ,code'⟩ := (prod a).mp aD
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M code code'
      obtain_dep ⟨p',α',code',ok⟩ := (sat a).mp ok
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M code code'
      exact ⟨pB,ακ,ok⟩
    · rintro ⟨pB,ακ,ok⟩
      obtain_dep ⟨a,code⟩ := I.total p α
      exact ⟨a,code,(read a).mpr ⟨(prod a).mpr ⟨p,pB,α,ακ,code⟩,(sat a).mpr ⟨p,α,code,ok⟩⟩⟩
  obtain_dep ⟨V,readV⟩ := table true
  obtain_dep ⟨W,readW⟩ := table false
  have rebase {p q a s u : M.Domain} (pB : M.mem p B) (qB : M.mem q B)
      (cs : Check_d M p a s) (cu : Check_d M q a u) {r : M.Domain} (rB : M.mem r B)
      (rp : Entry_d M r p R) (rq : Entry_d M r q R) :
      Mem_force_d M B R z r s t ↔ Mem_force_d M B R z r u t := by
    have sN := check_name_l M (check_range_l M Z) pB cs
    have uN := check_name_l M (check_range_l M Z) qB cu
    have e := check_force_bases_l ord Z pB qB cs cu rB rp rq
    exact ⟨mem_force_left_l ord Z sN uN name e,
      mem_force_left_l ord Z uN sN name (eq_force_symm_l Z sN uN e)⟩
  have positive {p α} (h : Rd_entry_d p α V) :
      ∃ a, Check_d M p α a ∧ Mem_force_d M B R z p a t := ((readV p α).mp h).2.2.2
  have negative {p α} (h : Rd_entry_d p α W) :
      ∃ a, Check_d M p α a ∧ Neg_d M B R z (fun r => Mem_force_d M B R z r a t) p :=
    ((readW p α).mp h).2.2.2
  have dense α (aκ : M.mem α κ) p : Dense_d M B R z (fun q => Rd_entry_d q α V ∨ Rd_entry_d q α W) p := by
    intro q qp
    obtain_dep ⟨a,ca,_,_⟩ := zf_check_l M Z qp.1 α
    by_cases hit : ∃ r, Below_d M B R z r q ∧ Mem_force_d M B R z r a t
    · obtain_dep ⟨r,rq,ra⟩ := hit
      obtain_dep ⟨b,cb,_,_⟩ := zf_check_l M Z rq.1 α
      have rb := (rebase qp.1 rq.1 ca cb rq.1 rq.2.2 (ord.refl r rq.1)).mp ra
      exact ⟨r,rq,.inl ((readV r α).mpr ⟨rq.1,aκ,rq.2.1,b,cb,rb⟩)⟩
    · exact ⟨q,below_refl_l ord qp.1 qp.2.1,.inr ((readW q α).mpr
        ⟨qp.1,aκ,qp.2.1,a,ca,fun r rq yes => hit ⟨r,rq,yes⟩⟩)⟩
  refine_pack ⟨V,W,fun p α h => ⟨((readV p α).mp h).1,((readV p α).mp h).2.1⟩,
    fun p α h => ⟨((readW p α).mp h).1,((readW p α).mp h).2.1⟩,dense,?_,?_,?_⟩
  · intro α p q qp
    obtain_dep ⟨b,cb,_,_⟩ := zf_check_l M Z qp.1 α
    constructor
    · intro hp
      obtain_dep ⟨a,ca,pa⟩ := positive hp
      have pB := ((readV p α).mp hp).1
      have qa := (regular_mem_l ord a t).1 p q pB qp pa
      exact (readV q α).mpr ⟨qp.1,((readV p α).mp hp).2.1,qp.2.1,b,cb,
        (rebase pB qp.1 ca cb qp.1 qp.2.2 (ord.refl q qp.1)).mp qa⟩
    · intro hp
      obtain_dep ⟨a,ca,na⟩ := negative hp
      have pB := ((readW p α).mp hp).1
      refine (readW q α).mpr ⟨qp.1,((readW p α).mp hp).2.1,qp.2.1,b,cb,?_⟩
      intro r rq rb
      have rp := below_trans_l ord pB rq qp
      exact na r rp ((rebase pB qp.1 ca cb rq.1 rp.2.2 rq.2.2).mpr rb)
  · intro p α pv pw
    obtain_dep ⟨a,ca,yes⟩ := positive pv
    obtain_dep ⟨b,cb,no⟩ := negative pw
    have pB := ((readV p α).mp pv).1
    have e := check_unique_l M Z.1 (check_ind_l M Z) p α a b ca cb
    exact no p (below_refl_l ord pB ((readV p α).mp pv).2.2.1) (e ▸ yes)
  · intro G generic x a α tx ground aκ
    have value {p s} (gp : G p) (cs : Check_d M p α s) : Qval_d M B R z G s a := by
      obtain_dep ⟨b,sb⟩ := name_value_l (R := R) (z := z) (U := G)
        (check_name_l M (check_range_l M Z) (generic.proper p gp).1 cs)
      exact (Gval_d.unique_l ord Z generic ⟨p,s,gp,cs,sb⟩ ground) ▸ sb
    have yes {p} (gp : G p) (pv : Rd_entry_d p α V) :
        (extension_l M Z B R z G).mem a x := by
      obtain_dep ⟨s,cs,force⟩ := positive pv
      exact (qval_mem_forcing_l ord Z generic (value gp cs) tx).mp ⟨p,gp,force⟩
    have no {p} (gp : G p) (pw : Rd_entry_d p α W) :
        ¬ (extension_l M Z B R z G).mem a x := by
      obtain_dep ⟨s,cs,force⟩ := negative pw
      have n := (generic_neg_l ord Z generic (mem_force_defined_l M Z.1 B R z s t)
        (regular_mem_l ord s t).1).mp ⟨p,gp,force⟩
      exact fun h => n ((qval_mem_forcing_l ord Z generic (value gp cs) tx).mpr h)
    obtain_dep ⟨p,gp⟩ := generic.inhabited
    obtain_dep ⟨r,gr,dec⟩ := generic_pick_l Z generic
      (show Defined_d M (fun q => Rd_entry_d q α V ∨ Rd_entry_d q α W) from by
        let ρ : Env M 3 := ⟨fun i => [α,W,V].get i,fun _ => V⟩
        let φ : UnarySchema 3 := {
          code := closedₛ .disj (rd_entry0_m .newest (.bound 1) (.bound 3)) (rd_entry0_m .newest (.bound 1) (.bound 2)) }
        refine ⟨3,φ,ρ,fun q => ?_⟩
        simp only [schema_read, φ, Formula.satisfies_disj_iff, rd_entry0_sat_l Z.1]
        rfl)
      gp (dense α aκ p)
    refine ⟨⟨fun h => ⟨r,gr,dec.resolve_right (fun rw => no gr rw h)⟩,?_⟩,
      ⟨fun h => ⟨r,gr,dec.resolve_left (fun rv => h (yes gr rv))⟩,?_⟩⟩
    · rintro ⟨p,gp,pv⟩
      exact yes gp pv
    · rintro ⟨p,gp,pw⟩
      exact no gp pw

end YesMetaZFC.SetTheory.Pmax
end _merged_0_NameDecisions

section _merged_1_NameDecisionCodes
/-! # 同一个遗传可数片段中的名称决定实码 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive Relative Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) in
/-- 用原有根关系码保存 `⟨p,⟨α,i⟩⟩`，只读取片段内的实际坍塌证书。 -/
set_predicate Co_name_label_d / co_name_label_m (H ω z f g b p α i) in M using hE :=
  ⟪∃ r ∈ H, ∃ x ∈ H, ∃ D ∈ H, ∃ T ∈ H, ∃ F ∈ H,
    kpair0_sat_l(r,α,i) ∧ kpair0_sat_l(x,p,r) ∧ Kc_iso_d(ω,z,f,g,b,D,T,F,x)⟫

theorem co_name_label_delta_l {n} (H ω z f g b p α i : Term n) :
    (co_name_label_m H ω z f g b p α i).IsDelta0 := by
  iterate 5 apply Formula.IsDelta0.existsMem
  exact .conj (kpair0_delta_l ..) (.conj (kpair0_delta_l ..) (kc_iso_delta_l ..))

variable (hE : Extensional M) in
/-- 单一实数谓词保存两侧决定及原加强图，并收录每个有证书的代码。 -/
set_predicate Co_name_real_d / co_name_real_m (H ω z o t f g V W R b) in M using hE :=
  ⟪∃ p ∈ H, ∃ α ∈ H,
    (Co_name_label_d(H,ω,z,f,g,b,p,α,o) ∧ rd_entry0_sat_l(p,α,V)) ∨
    (Co_name_label_d(H,ω,z,f,g,b,p,α,z) ∧ rd_entry0_sat_l(p,α,W)) ∨
    (Co_name_label_d(H,ω,z,f,g,b,p,α,t) ∧ rd_entry0_sat_l(p,α,R))⟫

theorem co_name_real_delta_l {n} (H ω z o t f g V W R b : Term n) :
    (co_name_real_m H ω z o t f g V W R b).IsDelta0 :=
  .existsMem _ (.existsMem _ (.disj
    (.conj (co_name_label_delta_l ..) (rd_entry0_delta_l ..))
    (.disj (.conj (co_name_label_delta_l ..) (rd_entry0_delta_l ..))
      (.conj (co_name_label_delta_l ..) (rd_entry0_delta_l ..)))))

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 有根实码的三项解码唯一。 -/
theorem Co_name_label_d.unique_l (ext : Extensional M) (wf : WellFounded M.mem)
    {H ω z f g b p α i q β j : M.Domain}
    (s : Co_name_label_d H ω z f g b p α i) (t : Co_name_label_d H ω z f g b q β j) :
    p = q ∧ α = β ∧ i = j := by
  obtain_dep ⟨r,_,x,_,D,_,T,_,F,_,tag,root,iso⟩ := s
  obtain_dep ⟨r',_,x',_,D',_,T',_,F',_,tag',root',iso'⟩ := t
  obtain rfl := iso.root_eq_l ext wf iso'
  obtain_dep ⟨pq,rr⟩ := kpair_injective_l M root root'
  exact ⟨pq,kpair_injective_l M tag (rr.symm ▸ tag')⟩

/-- 任意三个 HC 对象都能用同一组自然数坐标编码。 -/
theorem co_name_label_exists_l {ω Ω z f g H p α i : M.Domain}
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (lim : M.IsLimitOrdinal Ω)
    (wΩ : M.mem ω Ω) (zw : M.mem z ω) (hH : H_d I Ω H)
    (index : Kc_index_d I ω f g)
    (pH : M.mem p H) (aH : M.mem α H) (iH : M.mem i H) :
    ∃ b, Bc_binary_d ω b ∧ Co_name_label_d H ω z f g b p α i := by
  obtain_dep ⟨r,ai⟩ := (I).total α i
  have rH := ZF.h_kpair_limit_l Z hw lim wΩ hH aH iH ai
  obtain_dep ⟨x,px⟩ := (I).total p r
  have xH := ZF.h_kpair_limit_l Z hw lim wΩ hH pH rH px
  obtain_dep ⟨T,μ,tc,mΩ,⟨a,inj⟩⟩ := (hH x).mp xH
  obtain_dep ⟨e,em⟩ := (hΩ.2 μ (hΩ.1.mem mΩ)).mp mΩ
  obtain_dep ⟨h,ih⟩ := ZF.exists_compositionInjection Z I inj em
  have cover : Kc_cover_d ω T h x := ⟨tc.1,tc.2.1,fn0_of_function_l K ih.1,
    fun a _ b _ n _ an bn => ih.2 a b n an bn⟩
  obtain_dep ⟨b,D,F,bin,iso⟩ := kc_object_encode_l Z hw zw index cover
  have tH := (hH T).mpr (ZF.hmem_of_subset_l I Z lim tc.1 (fun _ h => h) wΩ ⟨h,ih⟩)
  have dH := ZF.h_subsets_l I Z lim hH (ZF.h_ordinal_l I Z lim hH wΩ) D iso.1
  have fH := kq_function_hmem_l Z hw lim wΩ hH dH tH (fn0_function_l K iso.fn_l)
  exact_pack ⟨b,bin,r,rH,x,xH,D,dH,T,tH,F,fH,ai,px,iso⟩

/-- 用地面决定图分离实际实数谓词。成员满外推保持所有代码及其解码。 -/
theorem co_name_real_set_image_l (ext : Extensional M) {N : Structure} (W₀ : N.Models ZF)
    (e : N.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ a b, M.mem b (e a) ↔ ∃ x, N.mem x a ∧ e x = b)
    {ℝ H ω z o t f g V W R : N.Domain} :
    ∃ A : N.Domain, ∀ b, M.mem b (e A) ↔ M.mem b (e ℝ) ∧
      Co_name_real_d (e H) (e ω) (e z) (e o) (e t) (e f) (e g) (e V) (e W) (e R) b := by
  let ρ : Env N 10 := ⟨fun i => [R,W,V,g,f,t,o,z,ω,H].get i,fun _ => H⟩
  let φ : UnarySchema 10 := {
    code := closedₛ co_name_real_m (.bound 10) (.bound 9) (.bound 8) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat b : φ.denote ρ b ↔
      Co_name_real_d (e H) (e ω) (e z) (e o) (e t) (e f) (e g) (e V) (e W) (e R) (e b) := by
    apply (UnarySchema.read_open _ _ ρ b).trans
    exact (delta0_image_l e ei ef (co_name_real_delta_l ..) (ρ.push b)).trans
      (co_name_real_sat_l ext (image_env_l e (ρ.push b)) ..)
  obtain_dep ⟨A,read⟩ := ZF.separation_exists_d W₀ φ ρ ℝ
  refine ⟨A,fun b => ⟨?_,?_⟩⟩
  · intro hb
    obtain ⟨r,hr,rfl⟩ := (ef A b).mp hb
    obtain_dep ⟨rr,rb⟩ := (read r).mp hr
    exact ⟨(image_member_l e ei ef).mpr rr,(sat r).mp rb⟩
  · rintro ⟨hb,code⟩
    obtain ⟨r,hr,rfl⟩ := (ef ℝ b).mp hb
    exact (image_member_l e ei ef).mpr ((read r).mpr ⟨hr,(sat r).mpr code⟩)

/-- 在原 L(ℝ) 中同时编码双侧决定及加强，在整个实际 HC 上恢复三张原图。 -/
theorem co_lr_name_real_codes_l {ω Ω B₀ K₀ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (hΩ : M.IsHartogsNumber I Ω ω)
    (lim : M.IsLimitOrdinal Ω) (wΩ : M.mem ω Ω) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀)
    {V W R : (InnerModel.Relative.lr_model_l Z).Domain}
    (scope : ∀ p α, Rd_entry_d p α V.val ∨ Rd_entry_d p α W.val ∨ Rd_entry_d p α R.val →
      Hmem_d I Ω p ∧ Hmem_d I Ω α) :
    ∃ A H z o t f g, La_d K₀ A ∧ M.MemberSubset A B₀ ∧ H_d I Ω H ∧
      (∀ x, ¬ M.mem x z) ∧ M.SuccessorOf o z ∧ M.mem o ω ∧
      M.SuccessorOf t o ∧ M.mem t ω ∧ Kc_index_d I ω f g ∧
      ∀ p α,
        (Rd_entry_d p α V.val ↔ ∃ b, M.mem b A ∧ Co_name_label_d H ω z f g b p α o) ∧
        (Rd_entry_d p α W.val ↔ ∃ b, M.mem b A ∧ Co_name_label_d H ω z f g b p α z) ∧
        (Rd_entry_d p α R.val ↔ ∃ b, M.mem b A ∧ Co_name_label_d H ω z f g b p α t) := by
  let N := InnerModel.Relative.lr_model_l Z
  let N₀ := InnerModel.Relative.lr_model_zf_l Z
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have ef := lr_inclusion_full_l Z
  have seed : Lr_seed_d Z ω B₀ K₀ := ⟨baire,tc⟩
  obtain_dep ⟨w,k,ew,ek,_,hk,HC⟩ := lr_hc_agreement_l Z hw hΩ
  obtain_dep ⟨H,HH⟩ := ZF.h_exists_l (kp_pair_l (ZF.modelsKP N₀)) N₀
    (hk.isCardinal N₀ (kp_pair_l (ZF.modelsKP N₀)))
  have hH : H_d I Ω (e H) := by
    intro x
    refine (ef H x).trans ((exists_congr fun y => ?_).trans (HC x).symm)
    exact ⟨fun ⟨m,eq⟩ => ⟨eq,(HH y).mp m⟩,fun ⟨eq,m⟩ => ⟨(HH y).mpr m,eq⟩⟩
  obtain_dep ⟨z,empty,zw⟩ := hw.1.1
  obtain_dep ⟨o,succ,ow⟩ := hw.1.2 z zw
  obtain_dep ⟨t,tsucc,tw⟩ := hw.1.2 o ow
  let z₀ : N.Domain := ⟨z,lr_ordinal_l Z ((hw.isOrdinal K).mem zw)⟩
  let o₀ : N.Domain := ⟨o,lr_ordinal_l Z ((hw.isOrdinal K).mem ow)⟩
  let t₀ : N.Domain := ⟨t,lr_ordinal_l Z ((hw.isOrdinal K).mem tw)⟩
  have zo : z ≠ o := fun h => empty z (h.symm ▸ succ.predecessor_mem)
  have zt : z ≠ t := fun h => empty o (h.symm ▸ tsucc.predecessor_mem)
  have ot : o ≠ t := fun h => KP.mem_irrefl_d K o (h.symm ▸ tsucc.predecessor_mem)
  obtain_dep ⟨f,g,ind⟩ := kc_index_exists_l Z hw
  let f₀ : N.Domain := ⟨f,lr_real_l Z baire ((baire.2 f).mpr (fn0_function_l K ind.fst))⟩
  let g₀ : N.Domain := ⟨g,lr_real_l Z baire ((baire.2 g).mpr (fn0_function_l K ind.snd))⟩
  let ℝ : N.Domain := ⟨B₀,(lr_iff_l Z seed _).mpr (lr_reals_in_seed_l Z seed)⟩
  obtain_dep ⟨A,hA⟩ := co_name_real_set_image_l Z.1 N₀ e ei ef
    (ℝ := ℝ) (H := H) (ω := w) (z := z₀) (o := o₀) (t := t₀)
    (f := f₀) (g := g₀) (V := V) (W := W) (R := R)
  have read b : M.mem b (e A) ↔ M.mem b B₀ ∧ Co_name_real_d (e H) ω z o t f g V.val W.val R.val b := by
    simpa only [e,ℝ,z₀,o₀,t₀,f₀,g₀,ew] using hA b
  have code {p α} (test : Rd_entry_d p α V.val ∨ Rd_entry_d p α W.val ∨ Rd_entry_d p α R.val)
      {i} (iw : M.mem i ω)
      (branch : ∀ b, Co_name_label_d (e H) ω z f g b p α i →
        (Co_name_label_d (e H) ω z f g b p α o ∧ Rd_entry_d p α V.val) ∨
        (Co_name_label_d (e H) ω z f g b p α z ∧ Rd_entry_d p α W.val) ∨
        (Co_name_label_d (e H) ω z f g b p α t ∧ Rd_entry_d p α R.val)) :
      ∃ b, M.mem b (e A) ∧ Co_name_label_d (e H) ω z f g b p α i := by
    obtain_dep ⟨pHC,aHC⟩ := scope p α test
    have hp := (hH p).mpr pHC
    have ha := (hH α).mpr aHC
    have hi := ZF.h_ordinal_l I Z lim hH (hΩ.1.transitive ω wΩ i iw)
    obtain_dep ⟨b,bb,label⟩ := co_name_label_exists_l Z hw hΩ lim wΩ zw hH ind hp ha hi
    exact ⟨b,(read b).mpr ⟨(baire.2 b).mpr (fn0_function_l K bb.1),p,hp,α,ha,branch b label⟩,label⟩
  refine_pack ⟨e A,e H,z,o,t,f,g,(lr_iff_l Z seed _).mp A.property,fun b bb => ((read b).mp bb).1,
    hH,empty,succ,ow,tsucc,tw,ind,fun p α => ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩⟩
  · exact fun h => code (.inl h) ow fun _ l => .inl ⟨l,h⟩
  · rintro ⟨b,bA,label⟩
    obtain_dep ⟨q,_,β,_,h⟩ := ((read b).mp bA).2
    rcases h with ⟨l,hq⟩ | ⟨l,hq⟩ | ⟨l,hq⟩
    · obtain ⟨rfl,rfl,_⟩ := label.unique_l Z.1 wf l
      exact hq
    · exact (zo (label.unique_l Z.1 wf l).2.2.symm).elim
    · exact (ot (label.unique_l Z.1 wf l).2.2).elim
  · exact fun h => code (.inr (.inl h)) zw fun _ l => .inr (.inl ⟨l,h⟩)
  · rintro ⟨b,bA,label⟩
    obtain_dep ⟨q,_,β,_,h⟩ := ((read b).mp bA).2
    rcases h with ⟨l,hq⟩ | ⟨l,hq⟩ | ⟨l,hq⟩
    · exact (zo (label.unique_l Z.1 wf l).2.2).elim
    · obtain ⟨rfl,rfl,_⟩ := label.unique_l Z.1 wf l
      exact hq
    · exact (zt (label.unique_l Z.1 wf l).2.2).elim
  · exact fun h => code (.inr (.inr h)) tw fun _ l => .inr (.inr ⟨l,h⟩)
  · rintro ⟨b,bA,label⟩
    obtain_dep ⟨q,_,β,_,h⟩ := ((read b).mp bA).2
    rcases h with ⟨l,hq⟩ | ⟨l,hq⟩ | ⟨l,hq⟩
    · exact (ot (label.unique_l Z.1 wf l).2.2.symm).elim
    · exact (zt (label.unique_l Z.1 wf l).2.2.symm).elim
    · obtain ⟨rfl,rfl,_⟩ := label.unique_l Z.1 wf l
      exact hq

end YesMetaZFC.SetTheory.Pmax
end _merged_1_NameDecisionCodes
