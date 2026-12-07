import YesMetaZFC.SetTheory.Pmax.Closure.ForcingOrderLR
import YesMetaZFC.Model.Forcing.Distributive.Extension
import YesMetaZFC.Model.Forcing.Extension.GenericSet

/-! # Pmax 泛型扩张保留 ω₁ 与整个遗传可数层 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 用真实名称商及规范地面包含表达第一不可数序数、正则性与 HC 的精确保持。 -/
noncomputable def Co_extension_hc_d (Z : M.Models ZF) (B R ω Ω : M.Domain) (G : M.Domain → Prop) : Prop :=
  let E := extension_l M Z B R B G
  ∃ ZE : E.Models ZF, ∃ (j : M.Domain → E.Domain) (H : E.Domain),
    Function.Injective j ∧ (∀ a y, E.mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y) ∧
    (∃ b, G b ∧ ∀ a s, Check_d M b a s → Qval_d M B R B G s (j a)) ∧
    (∀ x, E.mem x H ↔ ∃ p, G p ∧ j p = x) ∧ (∀ D, Gset_d (j B) (j R) (j B) (j D) H) ∧
    E.IsOmega (j ω) ∧ E.IsHartogsNumber (kp_pair_l (ZF.modelsKP ZE)) (j Ω) (j ω) ∧
    E.IsRegularCardinal (kp_pair_l (ZF.modelsKP ZE)) (j Ω) ∧
    (∀ Y F, E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZE)) F (j ω) (j Y) →
      ∃ f, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω Y ∧ j f = F) ∧
    (∀ x, Hmem_d (kp_pair_l (ZF.modelsKP ZE)) (j Ω) x ↔
      ∃ a, j a = x ∧ Hmem_d (kp_pair_l (ZF.modelsKP Z)) Ω a)

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 可数分配性给出旧函数图和旧可数覆盖，由同一覆盖双向读取 HC。 -/
private theorem co_distributive_hc_l {ω Ω B R : M.Domain} {G : M.Domain → Prop}
    (order : Cond_order_d M B R B) (generic : Generic_d M B R B G)
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (dist : Distributive_d (M := M) B R B ω)
    (bound : ∀ A, M.MemberSubset A Ω → M.CardinalLessOrEqual I A ω →
      ∃ b, M.mem b Ω ∧ M.MemberSubset A b) :
    Co_extension_hc_d Z B R ω Ω G := by
  let E := extension_l M Z B R B G
  obtain_dep ⟨p,hp⟩ := generic.inhabited
  obtain_dep ⟨ZE,j,values,full,inj,ow,_,functions,small,count,hartogs⟩ :=
    distributive_extension_l order Z generic hw dist hp
  let L := ZF.modelsKP ZE
  let J := kp_pair_l L
  have mem {a b : M.Domain} : E.mem (j a) (j b) ↔ M.mem a b := image_member_l j inj full
  have ok : E.IsHartogsNumber J (j Ω) (j ω) := hartogs Ω hΩ
  obtain_dep ⟨u,iu⟩ := ZF.exists_identityBijection Z I ω
  have wΩ := (hΩ.2 ω (hw.isOrdinal K)).mpr ⟨u,iu.1⟩
  have wΩ' : E.mem (j ω) (j Ω) := mem.mpr wΩ
  have card := ok.isCardinal ZE J
  have lim := ZF.infiniteCardinal_isLimitOrdinal ZE J ow (ZF.omega_cardinal_l J ZE ow)
    ⟨card,ZF.exists_inclusionInjection ZE J (ok.1.transitive.memberSubset wΩ')⟩
  have bound' A (sub : E.MemberSubset A (j Ω)) (size : E.CardinalLessOrEqual J A (j ω)) :
      ∃ b, E.mem b (j Ω) ∧ E.MemberSubset A b := by
    obtain_dep ⟨T,tΩ,tn,rfl⟩ := small Ω A sub size
    obtain_dep ⟨b,bΩ,tb⟩ := bound T tΩ tn
    exact ⟨j b,mem.mpr bΩ,fun x hx => by
      obtain ⟨a,ha,rfl⟩ := (full T x).mp hx
      exact mem.mpr (tb a ha)⟩
  have reg : E.IsRegularCardinal J (j Ω) := by
    refine ⟨card,lim.hasCofinalOrdinalSequence_self ZE J,?_⟩
    intro δ hδ
    obtain_dep ⟨F,hF⟩ := hδ
    have od := hF.isIncreasing.1.1.1
    rcases ok.1.trichotomy ZE.1 od (KP.difference_exists_d L) (KP.intersection_exists_d L (j Ω) δ) with eq | lt | smallδ
    · exact .inl (ZE.1.eq_of_same_members _ _ eq)
    · exact .inr lt
    · obtain_dep ⟨A,ran,un⟩ := hF.isLimit.2.2
      have fn := hF.isSetFunctionFromTo
      have fa : E.IsSetFunctionFromTo J F δ A := ⟨fn.1,fn.2.1,fun i hi => by
        obtain_dep ⟨a,_,ia⟩ := fn.2.2 i hi
        exact ⟨a,(ran a).mpr ⟨i,ia⟩,ia⟩⟩
      have onto a (aA : E.mem a A) : ∃ i, E.mem i δ ∧ E.PairMember J i a F := by
        obtain_dep ⟨i,ia⟩ := (ran a).mp aA
        exact ⟨i,fn.input_mem_of_pairMember ia,ia⟩
      have aΩ : E.MemberSubset A (j Ω) := fun a ha => ((onto a ha).elim fun _ h => fn.output_mem_of_pairMember h.2)
      have size := ZF.ordinal_image_bound_l J ZE (ow.isOrdinal L) ((ok.2 δ od).mp smallδ) fa onto
      obtain_dep ⟨b,bΩ,ab⟩ := bound' A aΩ size
      obtain_dep ⟨a,ha,ba⟩ := (un b).mp bΩ
      exact (KP.mem_irrefl_d L b ((ok.1.mem bΩ).transitive a (ab a ha) b ba)).elim
  obtain_dep ⟨z,_,zw⟩ := hw.1.1
  have cover x (hx : Hmem_d J (j Ω) x) : ∃ a, j a = x :=
    kc_hmem_range_l Z ZE j inj full ow zw
      (fun f hf => (functions ω f (fn0_function_l L hf)).imp fun _ h => h.2) ok hx
  obtain_dep ⟨H,hH,gset⟩ := generic.value_set_l Z order j
    (fun a => (gval_check_map_l order Z generic hp j values a (j a)).mpr rfl)
  refine_pack ⟨ZE,j,H,inj,full,⟨p,hp,values⟩,hH,gset,ow,ok,reg,functions,fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain ⟨a,rfl⟩ := cover x hx
    obtain_dep ⟨T,μ,tc,mΩ,⟨f,hf⟩⟩ := hx
    obtain_dep ⟨g,hg⟩ := (ok.2 μ (ok.1.mem mΩ)).mp mΩ
    have sz := ZF.exists_compositionInjection ZE J hf hg
    have TH := ZF.hmem_of_subset_l J ZE lim tc.1 (fun _ h => h) wΩ' sz
    obtain ⟨A,rfl⟩ := cover T TH
    have tr : M.TransitiveSet A := fun x hx y hy => mem.mp (tc.1 (j x) (mem.mpr hx) (j y) (mem.mpr hy))
    exact ⟨a,rfl,ZF.hmem_of_transitive_l I Z tr (mem.mp tc.2.1) wΩ ((count A).mp sz)⟩
  · rintro ⟨a,rfl,T,μ,tc,mΩ,⟨f,hf⟩⟩
    exact ZF.hmem_of_transitive_l J ZE (image_transitive_l j full tc.1) (mem.mpr tc.2.1) (mem.mpr mΩ)
      ⟨j f,image_injection_l (hEN := ZE.1) (hPN := KP.exists_pair L) j inj full hf⟩

omit Z in
/-- 在同一个 L(ℝ) 的实际 Pmax 上，每个普通泛型扩张保持正则 ω₁、旧值序列和整个 HC。 -/
theorem co_pmax_extension_lr_l (CM : M.Models ZFC) {ω Ω Λ m B₀ K₀ z : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) Ω ω)
    (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) c)
    (Λm : M.mem Λ m) (meas : Measurable_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) m)
    (baire : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω B₀) (tc : Tc_d B₀ K₀) :
    let V := ZFC.models_zf_l CM
    let W := InnerModel.Relative.lr_model_zf_l V
    let N := InnerModel.Relative.lr_model_l V
    ∃ w k z₀ B R : N.Domain, w.val = ω ∧ k.val = Ω ∧ z₀.val = z ∧ Co_pmax_poset_d W w k z₀ B R ∧
      Co_pmax_poset_d V ω Ω z B.val R.val ∧
      ∀ G, Generic_d N B R B G → Co_extension_hc_d W B R w k G := by
  dsimp only
  let V := ZFC.models_zf_l CM
  let W := InnerModel.Relative.lr_model_zf_l V
  let N := InnerModel.Relative.lr_model_l V
  let I₀ := kp_pair_l (ZF.modelsKP V)
  let J := kp_pair_l (ZF.modelsKP W)
  obtain_dep ⟨w,k,z₀,B,R,ew,ek,ez,ow,ok,inner,outer,_,dist,_⟩ :=
    co_pmax_forcing_lr_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := lr_inclusion_full_l V
  obtain_dep ⟨f,id⟩ := ZF.exists_identityBijection V I₀ ω
  have wΩ := (hΩ.2 ω (hw.isOrdinal (ZF.modelsKP V))).mpr ⟨f,id.1⟩
  have reg := ZFC.hartogs_regular_l I₀ CM hw ⟨ZF.omega_cardinal_l I₀ V hw,f,id.1⟩ hΩ
  have bound (A : N.Domain) (sub : N.MemberSubset A k) (size : N.CardinalLessOrEqual J A w) :
      ∃ b, N.mem b k ∧ N.MemberSubset A b := by
    have sub' : M.MemberSubset (e A) Ω := fun x hx => by
      obtain ⟨a,ha,rfl⟩ := (full A x).mp hx
      exact ek ▸ (image_member_l e ei full (a := a) (b := k)).mpr (sub a ha)
    obtain_dep ⟨g,hg⟩ := size
    have size' : M.CardinalLessOrEqual I₀ (e A) ω := by
      rw [← ew]
      exact ⟨e g,image_injection_l (hEN := V.1) (hPN := KP.exists_pair (ZF.modelsKP V)) e ei full hg⟩
    obtain_dep ⟨b,bΩ,ab⟩ := (ZF.small_subset_bounded_l I₀ V reg sub' wΩ size').exists_bound
    obtain_dep ⟨c,cΩ,bc⟩ := reg.isLimitOrdinal.2.2 b bΩ
    have ck : M.mem c (e k) := by
      change M.mem c k.val
      rw [ek]
      exact cΩ
    obtain ⟨d,dk,rfl⟩ := (full k c).mp ck
    refine ⟨d,dk,fun a ha => (image_member_l e ei full).mp ?_⟩
    exact (ab (e a) ((image_member_l e ei full).mpr ha)).elim
      (fun h => h.symm ▸ bc) ((hΩ.1.mem cΩ).transitive b bc (e a))
  exact_pack ⟨w,k,z₀,B,R,ew,ek,ez,inner,outer,fun _ g => co_distributive_hc_l W inner.order g ow ok dist bound⟩

end YesMetaZFC.SetTheory.Pmax
