import YesMetaZFC.SetTheory.Pmax.Closure.NameDecisions
import YesMetaZFC.SetTheory.Pmax.Parameter.HCNativeCollapse
import YesMetaZFC.SetTheory.Pmax.Parameter.HCLR
import YesMetaZFC.SetTheory.HereditaryPairBound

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
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 有根实码的三项解码唯一。 -/
theorem Co_name_label_d.unique_l (ext : Extensional M) (wf : WellFounded M.mem)
    {H ω z f g b p α i q β j : M.Domain}
    (s : Co_name_label_d H ω z f g b p α i) (t : Co_name_label_d H ω z f g b q β j) :
    p = q ∧ α = β ∧ i = j := by
  obtain ⟨r,_,x,_,D,_,T,_,F,_,tag,root,iso⟩ := s
  obtain ⟨r',_,x',_,D',_,T',_,F',_,tag',root',iso'⟩ := t
  obtain rfl := iso.root_eq_l ext wf iso'
  obtain ⟨pq,rr⟩ := kpair_injective_l M root root'
  exact ⟨pq,kpair_injective_l M tag (rr.symm ▸ tag')⟩

/-- 任意三个 HC 对象都能用同一组自然数坐标编码。 -/
theorem co_name_label_exists_l {ω Ω z f g H p α i : M.Domain}
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (lim : M.IsLimitOrdinal Ω)
    (wΩ : M.mem ω Ω) (zw : M.mem z ω) (hH : H_d I Ω H)
    (index : Kc_index_d I ω f g)
    (pH : M.mem p H) (aH : M.mem α H) (iH : M.mem i H) :
    ∃ b, Bc_binary_d ω b ∧ Co_name_label_d H ω z f g b p α i := by
  obtain ⟨r,ai⟩ := (I).total α i
  have rH := ZF.h_kpair_limit_l Z hw lim wΩ hH aH iH ai
  obtain ⟨x,px⟩ := (I).total p r
  have xH := ZF.h_kpair_limit_l Z hw lim wΩ hH pH rH px
  obtain ⟨T,μ,tc,mΩ,⟨a,inj⟩⟩ := (hH x).mp xH
  obtain ⟨e,em⟩ := (hΩ.2 μ (hΩ.1.mem mΩ)).mp mΩ
  obtain ⟨h,ih⟩ := ZF.exists_compositionInjection Z I inj em
  have cover : Kc_cover_d ω T h x := ⟨tc.1,tc.2.1,fn0_of_function_l K ih.1,
    fun a _ b _ n _ an bn => ih.2 a b n an bn⟩
  obtain ⟨b,D,F,bin,iso⟩ := kc_object_encode_l Z hw zw index cover
  have tH := (hH T).mpr (ZF.hmem_of_subset_l I Z lim tc.1 (fun _ h => h) wΩ ⟨h,ih⟩)
  have dH := ZF.h_subsets_l I Z lim hH (ZF.h_ordinal_l I Z lim hH wΩ) D iso.1
  have fH := kq_function_hmem_l Z hw lim wΩ hH dH tH (fn0_function_l K iso.fn_l)
  exact ⟨b,bin,r,rH,x,xH,D,dH,T,tH,F,fH,ai,px,iso⟩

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
  obtain ⟨A,read⟩ := ZF.separation_exists_d W₀ φ ρ ℝ
  refine ⟨A,fun b => ⟨?_,?_⟩⟩
  · intro hb
    obtain ⟨r,hr,rfl⟩ := (ef A b).mp hb
    obtain ⟨rr,rb⟩ := (read r).mp hr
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
  obtain ⟨w,k,ew,ek,_,hk,HC⟩ := lr_hc_agreement_l Z hw hΩ
  obtain ⟨H,HH⟩ := ZF.h_exists_l (kp_pair_l (ZF.modelsKP N₀)) N₀
    (hk.isCardinal N₀ (kp_pair_l (ZF.modelsKP N₀)))
  have hH : H_d I Ω (e H) := by
    intro x
    refine (ef H x).trans ((exists_congr fun y => ?_).trans (HC x).symm)
    exact ⟨fun ⟨m,eq⟩ => ⟨eq,(HH y).mp m⟩,fun ⟨eq,m⟩ => ⟨(HH y).mpr m,eq⟩⟩
  obtain ⟨z,empty,zw⟩ := hw.1.1
  obtain ⟨o,succ,ow⟩ := hw.1.2 z zw
  obtain ⟨t,tsucc,tw⟩ := hw.1.2 o ow
  let z₀ : N.Domain := ⟨z,lr_ordinal_l Z ((hw.isOrdinal K).mem zw)⟩
  let o₀ : N.Domain := ⟨o,lr_ordinal_l Z ((hw.isOrdinal K).mem ow)⟩
  let t₀ : N.Domain := ⟨t,lr_ordinal_l Z ((hw.isOrdinal K).mem tw)⟩
  have zo : z ≠ o := fun h => empty z (h.symm ▸ succ.predecessor_mem)
  have zt : z ≠ t := fun h => empty o (h.symm ▸ tsucc.predecessor_mem)
  have ot : o ≠ t := fun h => KP.mem_irrefl_d K o (h.symm ▸ tsucc.predecessor_mem)
  obtain ⟨f,g,ind⟩ := kc_index_exists_l Z hw
  let f₀ : N.Domain := ⟨f,lr_real_l Z baire ((baire.2 f).mpr (fn0_function_l K ind.fst))⟩
  let g₀ : N.Domain := ⟨g,lr_real_l Z baire ((baire.2 g).mpr (fn0_function_l K ind.snd))⟩
  let ℝ : N.Domain := ⟨B₀,(lr_iff_l Z seed _).mpr (lr_reals_in_seed_l Z seed)⟩
  obtain ⟨A,hA⟩ := co_name_real_set_image_l Z.1 N₀ e ei ef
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
    obtain ⟨pHC,aHC⟩ := scope p α test
    have hp := (hH p).mpr pHC
    have ha := (hH α).mpr aHC
    have hi := ZF.h_ordinal_l I Z lim hH (hΩ.1.transitive ω wΩ i iw)
    obtain ⟨b,bb,label⟩ := co_name_label_exists_l Z hw hΩ lim wΩ zw hH ind hp ha hi
    exact ⟨b,(read b).mpr ⟨(baire.2 b).mpr (fn0_function_l K bb.1),p,hp,α,ha,branch b label⟩,label⟩
  refine ⟨e A,e H,z,o,t,f,g,(lr_iff_l Z seed _).mp A.property,fun b bb => ((read b).mp bb).1,
    hH,empty,succ,ow,tsucc,tw,ind,fun p α => ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩⟩
  · exact fun h => code (.inl h) ow fun _ l => .inl ⟨l,h⟩
  · rintro ⟨b,bA,label⟩
    obtain ⟨q,_,β,_,h⟩ := ((read b).mp bA).2
    rcases h with ⟨l,hq⟩ | ⟨l,hq⟩ | ⟨l,hq⟩
    · obtain ⟨rfl,rfl,_⟩ := label.unique_l Z.1 wf l
      exact hq
    · exact (zo (label.unique_l Z.1 wf l).2.2.symm).elim
    · exact (ot (label.unique_l Z.1 wf l).2.2).elim
  · exact fun h => code (.inr (.inl h)) zw fun _ l => .inr (.inl ⟨l,h⟩)
  · rintro ⟨b,bA,label⟩
    obtain ⟨q,_,β,_,h⟩ := ((read b).mp bA).2
    rcases h with ⟨l,hq⟩ | ⟨l,hq⟩ | ⟨l,hq⟩
    · exact (zo (label.unique_l Z.1 wf l).2.2).elim
    · obtain ⟨rfl,rfl,_⟩ := label.unique_l Z.1 wf l
      exact hq
    · exact (zt (label.unique_l Z.1 wf l).2.2).elim
  · exact fun h => code (.inr (.inr h)) tw fun _ l => .inr (.inr ⟨l,h⟩)
  · rintro ⟨b,bA,label⟩
    obtain ⟨q,_,β,_,h⟩ := ((read b).mp bA).2
    rcases h with ⟨l,hq⟩ | ⟨l,hq⟩ | ⟨l,hq⟩
    · exact (ot (label.unique_l Z.1 wf l).2.2.symm).elim
    · exact (zt (label.unique_l Z.1 wf l).2.2.symm).elim
    · obtain ⟨rfl,rfl,_⟩ := label.unique_l Z.1 wf l
      exact hq

end YesMetaZFC.SetTheory.Pmax
