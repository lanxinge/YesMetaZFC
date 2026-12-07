import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealObject
import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.SetTheory.Collapse.RelationExistence
import YesMetaZFC.SetTheory.Pmax.Condition.OrderCountable
import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax

section _merged_0_HCRealImage
/-! # 共用实数的成员满模型共用遗传可数对象 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
variable (e : M.Domain → N.Domain) (ei : Function.Injective e)
variable (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
local_alias "K" => ZF.modelsKP Z
local_alias "L" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l L

include Z W ei ef

/-- 对象在外层有可数传递覆盖时，只需三份实数的原像，就能在内层恢复同一坍塌根。 -/
theorem kc_cover_range_l {ω z : M.Domain} (hw : N.IsOmega (e ω)) (zw : M.mem z ω)
    (reals : ∀ b, Fn0_d (e ω) (e ω) b → ∃ a, e a = b)
    {T h x : N.Domain} (cover : Kc_cover_d (e ω) T h x) : ∃ a, e a = x := by
  have mem {a b : M.Domain} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  have entry := image_entry_iff_l e ei ef (KP.exists_pair K) W.1
  obtain_dep ⟨f,g,index⟩ := kc_index_exists_l W hw
  obtain_dep ⟨b,D,F,real,code⟩ := kc_object_encode_l W hw (mem.mpr zw) index cover
  obtain ⟨f₀,rfl⟩ := reals f index.fst
  obtain ⟨g₀,rfl⟩ := reals g index.snd
  obtain ⟨b₀,rfl⟩ := reals b real.1
  let ρ : Env M 3 := ⟨fun i => [f₀,g₀,b₀].get i,fun _ => z⟩
  let φ : UnarySchema 3 := {
    code := closedₛ[kc_bit_closed_l _ _ _ _ _ rfl rfl rfl rfl rfl] kc_bit_m (.bound 1) (.bound 2) (.bound 3) .newest .newest }
  obtain ⟨D₀,hD⟩ := ZF.separation_exists_d Z φ ρ ω
  have bit k : Kc_bit_d f₀ g₀ b₀ k k ↔ Kc_bit_d (e f₀) (e g₀) (e b₀) (e k) (e k) := by
    let η := ρ.push k
    exact (kc_bit_sat_l Z.1 η (.bound 1) (.bound 2) (.bound 3) .newest .newest).symm.trans
      ((delta0_image_l e ei ef (kc_bit_delta_l ..) η).trans
        (kc_bit_sat_l W.1 (image_env_l e η) (.bound 1) (.bound 2) (.bound 3) .newest .newest))
  have dom k : M.mem k D₀ ↔ N.mem (e k) D := by
    refine (hD k).trans ⟨fun ⟨kw,h⟩ => (code.2.1 (e k) (mem.mpr kw)).mpr ((bit k).mp ?_),fun h => ?_⟩
    · exact (kc_bit_sat_l Z.1 (ρ.push k) (.bound 1) (.bound 2) (.bound 3) .newest .newest).mp h
    · have kw := mem.mp (code.1 (e k) h)
      exact ⟨kw,(kc_bit_sat_l Z.1 (ρ.push k) (.bound 1) (.bound 2) (.bound 3) .newest .newest).mpr
        ((bit k).mpr ((code.2.1 (e k) (mem.mpr kw)).mp h))⟩
  have de : e D₀ = D := W.1.eq_of_same_members _ _ fun k => by
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := (ef D₀ k).mp h
      exact (dom i).mp hi
    · intro h
      obtain ⟨i,_,rfl⟩ := (ef ω k).mp (code.1 k h)
      exact mem.mpr ((dom i).mpr h)
  let ψ : BinarySchema 3 := {
    code := closedₛ[kc_edge_closed_l _ _ _ _ _ rfl rfl rfl rfl rfl] kc_edge_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest }
  obtain_dep ⟨R₀,_,hR⟩ := ZF.exists_setRelationOn_of_denote Z I ψ ρ D₀
  have edge i j (iD : M.mem i D₀) (jD : M.mem j D₀) :
      Rd_entry_d i j R₀ ↔ Kc_edge_d (e f₀) (e g₀) (e b₀) (e i) (e j) := by
    let η := (ρ.push i).push j
    exact (hR i j).trans ((and_iff_right iD).trans ((and_iff_right jD).trans
      ((delta0_image_l e ei ef (kc_edge_delta_l ..) η).trans
        (kc_edge_sat_l W.1 (image_env_l e η) (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest))))
  have read i j (iD : N.mem i D) (jD : N.mem j D) :
      Rd_entry_d i j (e R₀) ↔ Kc_edge_d (e f₀) (e g₀) (e b₀) i j := by
    obtain ⟨i₀,hi,rfl⟩ := (ef D₀ i).mp (de.symm ▸ iD)
    obtain ⟨j₀,hj,rfl⟩ := (ef D₀ j).mp (de.symm ▸ jD)
    exact (entry i₀ j₀ R₀).symm.trans (edge i₀ j₀ hi hj)
  have graph : Wc_graph_d D (e R₀) F := by
    refine ⟨fun p hp => ?_,fun i a ia => ?_⟩
    · obtain_dep ⟨i,_,a,_,pair⟩ := code.fn_l.1 p hp
      exact ⟨i,a,pair⟩
    · have bound := code.fn_l.bound_l ia
      refine ⟨bound.1,fun j jD _ => (code.fn_l.2.1 j jD).imp fun _ h => h.2,fun y => ?_⟩
      constructor
      · intro ya
        obtain_dep ⟨j,jD,jy⟩ := code.2.2.2.2.2.1 y (code.2.2.2.1 a bound.2 y ya)
        exact ⟨j,jD,(read j i jD bound.1).mpr ((code.edge_l jy ia).mpr ya),jy⟩
      · rintro ⟨j,jD,ji,jy⟩
        exact (code.edge_l jy ia).mp ((read j i jD bound.1).mp ji)
  have well := wf_of_collapse_l W code.fn_l graph
  have well₀ : Wf_rel_d D₀ R₀ := by
    intro A sub ne
    have eA : N.MemberSubset (e A) D := fun y ye => by
      obtain ⟨a,ha,rfl⟩ := (ef A y).mp ye
      exact (dom a).mp (sub a ha)
    obtain_dep ⟨a,aA⟩ := ne
    obtain_dep ⟨y,ye,min⟩ := well (e A) eA ⟨e a,mem.mpr aA⟩
    obtain ⟨s,sA,rfl⟩ := (ef A y).mp ye
    exact ⟨s,sA,fun t tA ts => min (e t) (mem.mpr tA) ((entry t s R₀).mp ts)⟩
  obtain_dep ⟨Y,F₀,fn,collapse,_,_⟩ := wc_collapse_l K (ZF.separates_l Z) well₀
  have zD := (dom z).mpr (code.fn_l.bound_l code.root_l).1
  obtain_dep ⟨a,_,za⟩ := fn.2.1 z zD
  let η : Env M 3 := ⟨fun i => [D₀,R₀,F₀].get i,fun _ => D₀⟩
  have moved : Wc_graph_d (e D₀) (e R₀) (e F₀) :=
    (wc_graph0_sat_l W.1 (image_env_l e η) (.bound 0) (.bound 1) (.bound 2)).mp
      ((delta0_image_l e ei ef (wc_graph0_delta_l (.bound 0) (.bound 1) (.bound 2)) η).mp
        ((wc_graph0_sat_l Z.1 η (.bound 0) (.bound 1) (.bound 2)).mpr collapse))
  exact ⟨a,wc_value_unique_l W.1 (ZF.separates_l W) well
    ⟨e F₀,de ▸ moved,(entry z a F₀).mp za⟩ ⟨F,graph,code.root_l⟩⟩

/-- 相同的实数提升为对完整遗传可数层的满覆盖。 -/
theorem kc_hmem_range_l {ω z : M.Domain} (hw : N.IsOmega (e ω)) (zw : M.mem z ω)
    (reals : ∀ b, Fn0_d (e ω) (e ω) b → ∃ a, e a = b) {Ω x : N.Domain}
    (hΩ : N.IsHartogsNumber J Ω (e ω)) (hc : Hmem_d J Ω x) : ∃ a, e a = x := by
  obtain_dep ⟨T,μ,tc,μΩ,⟨f,inj⟩⟩ := hc
  obtain_dep ⟨g,ig⟩ := (hΩ.2 μ (hΩ.1.mem μΩ)).mp μΩ
  obtain_dep ⟨h,ih⟩ := ZF.exists_compositionInjection W J inj ig
  exact kc_cover_range_l Z W e ei ef hw zw reals ⟨tc.1,tc.2.1,fn0_of_function_l L ih.1,
    fun a _ b _ i _ ai bi => ih.2 a b i ai bi⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_HCRealImage

section _merged_1_HCLR
/-! # L(ℝ) 与母背景的共同第一不可数序数及遗传可数层 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "L" => InnerModel.Relative.lr_model_l Z
local_alias "W" => InnerModel.Relative.lr_model_zf_l Z
local_alias "J" => kp_pair_l (ZF.modelsKP W)

/-- L(ℝ) 的字面包含保持给定集合的全部成员。 -/
theorem lr_inclusion_full_l (a : (L).Domain) (y : M.Domain) :
    M.mem y a.val ↔ ∃ b : (L).Domain, (L).mem b a ∧ b.val = y :=
  ⟨fun h => ⟨(⟨y,lr_transitive_l Z a.property h⟩ : (L).Domain),h,rfl⟩,
    fun ⟨_,h,eq⟩ => Eq.mp (congrArg (fun t => M.mem t a.val) eq) h⟩

/-- 同一第一不可数序数上的遗传可数性在 L(ℝ) 和母背景间逐对象一致。 -/
theorem lr_hc_agreement_l {ω Ω : M.Domain} (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) :
    ∃ (w k : (L).Domain), w.val = ω ∧ k.val = Ω ∧ (L).IsOmega w ∧ (L).IsHartogsNumber J k w ∧
      ∀ x, Hmem_d I Ω x ↔ ∃ y : (L).Domain, y.val = x ∧ Hmem_d J k y := by
  let e : (L).Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have ef := lr_inclusion_full_l Z
  obtain_dep ⟨w,ow⟩ := ZF.exists_omega W
  have image : M.IsOmega (e w) := image_omega_l (hEN := Z.1) e ei ef W
    (fun _ => KP.mem_minimal_exists_d K) ow (fun t => KP.difference_exists_d K t (e w))
  have ew : e w = ω := Z.1.eq_of_same_members _ _ (fun t => ⟨image.2 ω hw.1 t,hw.2 (e w) image.1 t⟩)
  obtain_dep ⟨z,_,zw⟩ := ow.1.1
  obtain_dep ⟨B,baire⟩ := baire_exists_l I Z image
  have reals b (h : Fn0_d (e w) (e w) b) : ∃ a : (L).Domain, e a = b :=
    ⟨⟨b,lr_real_l Z baire ((baire.2 b).mpr (fn0_function_l K h))⟩,rfl⟩
  have inside {x} (h : Hmem_d I Ω x) : ∃ a : (L).Domain, e a = x :=
    kc_hmem_range_l W Z e ei ef image zw reals (ew.symm ▸ hΩ) h
  have card := hΩ.isCardinal Z I
  have wo : M.mem ω Ω := by
    obtain_dep ⟨t,eq⟩ := ZF.exists_identityBijection Z I ω
    exact (hΩ.2 ω (hw.isOrdinal K)).mpr ⟨t,eq.1⟩
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw)
    ⟨card,ZF.exists_inclusionInjection Z I (hΩ.1.transitive.memberSubset wo)⟩
  obtain_dep ⟨H,hH⟩ := ZF.h_exists_l I Z card
  have wH := ZF.h_ordinal_l I Z lim hH wo
  have injection {a b : (L).Domain} {f : M.Domain} (fa : Hmem_d I Ω f)
      (inj : M.IsSetInjectionFromTo I f (e a) (e b)) : (L).CardinalLessOrEqual J a b := by
    obtain ⟨f₀,rfl⟩ := inside fa
    let ρ : Env L 3 := ⟨fun i => [a,b,f₀].get i,fun _ => a⟩
    have old := (co_inj0_sat_l Z.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)).mpr
      ((co_inj0_iff_l K).mpr inj)
    exact ⟨f₀,(co_inj0_iff_l (ZF.modelsKP W)).mp
      ((co_inj0_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
        ((delta0_image_l e ei ef (co_inj0_delta_l (.bound 0) (.bound 1) (.bound 2)) ρ).mpr old))⟩
  let k : (L).Domain := ⟨Ω,lr_ordinal_l Z hΩ.1⟩
  have ko : (L).IsOrdinal k := image_ordinal_reflect_l e ei ef Z.1 hΩ.1
  have hartogs : (L).IsHartogsNumber J k w := by
    refine ⟨ko,fun a oa => ⟨?_,?_⟩⟩
    · intro ak
      have ak' : M.mem (e a) Ω := ak
      have oa' := hΩ.1.mem ak'
      obtain_dep ⟨f,inj⟩ := (hΩ.2 (e a) oa').mp ak'
      have aH := ZF.h_ordinal_l I Z lim hH ak'
      exact injection ((hH f).mp (kq_function_hmem_l Z hw lim wo hH aH wH inj.1))
        (Eq.mp (congrArg (M.IsSetInjectionFromTo I f (e a)) ew.symm) inj)
    · rintro ⟨f,inj⟩
      have inM := image_injection_l (hEN := Z.1) (hPN := KP.exists_pair K) e ei ef inj
      have test : M.CardinalLessOrEqual I (e a) ω :=
        ⟨e f,Eq.mp (congrArg (M.IsSetInjectionFromTo I (e f) (e a)) ew) inM⟩
      exact (hΩ.2 (e a) (image_ordinal_l e ei ef W.1 (fun _ => KP.mem_minimal_exists_d K) oa)).mpr test
  refine_pack ⟨w,k,ew,rfl,ow,hartogs,fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain ⟨y,rfl⟩ := inside hx
    obtain_dep ⟨T,μ,tc,μΩ,⟨f,inj⟩⟩ := hx
    obtain_dep ⟨g,ig⟩ := (hΩ.2 μ (hΩ.1.mem μΩ)).mp μΩ
    obtain_dep ⟨h,count⟩ := ZF.exists_compositionInjection Z I inj ig
    have TH := (hH T).mpr (ZF.hmem_of_subset_l I Z lim tc.1 (fun _ v => v) wo ⟨h,count⟩)
    obtain ⟨A,rfl⟩ := inside ((hH T).mp TH)
    have size := injection ((hH h).mp (kq_function_hmem_l Z hw lim wo hH TH wH count.1))
      (Eq.mp (congrArg (M.IsSetInjectionFromTo I h (e A)) ew.symm) count)
    have tr : (L).TransitiveSet A := fun a aA b ba => tc.1 (e a) aA (e b) ba
    have wk : (L).mem w k := Eq.mp (congrArg (fun t => M.mem t Ω) ew.symm) wo
    exact ⟨y,rfl,ZF.hmem_of_transitive_l J W tr tc.2.1 wk size⟩
  · rintro ⟨y,rfl,T,μ,tc,μk,⟨f,inj⟩⟩
    exact ZF.hmem_of_transitive_l I Z (image_transitive_l e ef tc.1) tc.2.1 μk
      ⟨e f,image_injection_l (hEN := Z.1) (hPN := KP.exists_pair K) e ei ef inj⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_HCLR
