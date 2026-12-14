import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverWindow

/-! # 预置 K 中 δ 幂集的实际编号

保留调用者任意 μ 小参数；来自 K 的 GCH 编号、被编号的幂集和上界
取自同一次构造。在最小反例高度以下，编号上界的原像必有不可数共尾度。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ τ X D₀ : M.Domain}
  (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ) (wm : M.mem ω μ)
  (hd : M.IsHartogsNumber I δ μ) (bad : Dj_failure_d k ω μ τ X)
  (no : ¬ Im_measurable_d Z) (extra : M.CardinalLessOrEqual I D₀ μ)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "d" => (⟨δ,dj_core_ordinal_l Z δ hd.1⟩ : K.Domain)

include hw inf wm hd bad no extra
theoremₛ Dj_failure_d.row_reserve_l :
    ∃ (u : K.Domain) (P e D : M.Domain),
      K.IsHartogsNumber J u d ∧ M.MemberSubset u.val τ ∧
      Dj_power_d k ω δ P ∧ Dj_core_d k ω P ∧ Dj_core_d k ω e ∧
      M.IsSetInjectionFromTo I e P u.val ∧
      M.CardinalLessOrEqual I D μ ∧ M.MemberSubset D₀ D ∧
      ∀ ⦃κ η B j A Φ⦄, Dj_lift_d k ω μ δ κ τ η B j A Φ →
        (∀ y, M.mem y D → ∃ x, Rd_entry_d x y j) →
        ∃ σ T f, Rd_entry_d σ u.val j ∧ Rd_entry_d T P j ∧ Rd_entry_d f e j ∧
          ((σ = η ∧ u.val = τ) ∨ Lr_wide_d ω σ) := by
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨u,nu⟩ := ZF.exists_hartogsNumber W J d
  obtainₛ w,wo := ⟪ωₛ[K]⟫ via W
  have eq := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full wo hw
  have cd := KP.kp_cardinal_reflect_l l k Subtype.val im.inj im.full (a := d) (hd.isCardinal Z I)
  have wd : K.mem w d := Eq.mpr (congrArg (fun t => M.mem t δ) eq) ((hd.2 ω (hw.isOrdinal k)).mpr inf.2)
  have id' : K.IsInfiniteCardinal J w d := ⟨cd,ZF.exists_inclusionInjection W J (cd.1.transitive w wd)⟩
  obtainₛ P,pow := ⟪𝒫(d)⟫ via W
  obtain_dep ⟨e,bij⟩ := dj_core_gch_l C hw no w d P u wo id' pow nu
  let t : K.Domain := ⟨τ,dj_core_ordinal_l Z τ bad.ordinal⟩
  have card := bad.cardinal_l Z hw inf.1.1
  have dt : K.mem d t := bad.successor_below_l (M := M) C hw inf hd
  have sub : M.MemberSubset u.val τ := by
    rcases KP.ordinal_trichotomy_l l nu.1 card.1 with same | lt | gt
    · exact (congrArg Subtype.val same) ▸ fun _ h => h
    · exact bad.ordinal.transitive _ lt
    · exact (ZF.cardinal_not_le_member_l J W card dt ((nu.2 t card.1).mp gt)).elim
  obtainₛ D₁,add := ⟪D₀ ∪ {u.val}⟫
  obtainₛ D₂,put := ⟪D₁ ∪ {P.val}⟫
  obtainₛ D,tag := ⟪D₂ ∪ {e.val}⟫
  have sm := ZF.infinite_insert_l I Z hw inf
    (ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf extra add) put) tag
  have keep x hx := (tag x).mpr (.inl ((put x).mpr (.inl hx)))
  refine ⟨u,P.val,e.val,D,nu,sub,?_,P.property,e.property,
    KP.kp_injection_image_l l k Subtype.val im.inj im.full bij.1,sm,
    fun x hx => keep x ((add x).mpr (.inl hx)),?_⟩
  · intro x
    constructor
    · intro xp
      let y : K.Domain := ⟨x,P.property.transitive_l Z xp⟩
      exact ⟨fun a ax => (pow y).mp xp ⟨a,y.property.transitive_l Z ax⟩ ax,y.property⟩
    · rintro ⟨low,core⟩
      exact (pow ⟨x,core⟩).mpr (fun a ax => low a.val ax)
  intro κ η B j A Φ g hit
  obtain_dep ⟨σ,su⟩ := hit u.val (keep u.val ((add _).mpr (.inr rfl)))
  obtain_dep ⟨T,tp⟩ := hit P.val ((tag _).mpr (.inl ((put _).mpr (.inr rfl))))
  obtain_dep ⟨f,fe⟩ := hit e.val ((tag _).mpr (.inr rfl))
  refine ⟨σ,T,f,su,tp,fe,?_⟩
  rcases KP.ordinal_trichotomy_l l nu.1 card.1 with same | lt | gt
  · have ut : u.val = τ := congrArg Subtype.val same
    exact .inl ⟨g.toLr_map_d.inj_l (ut ▸ su) g.image,ut⟩
  · have reg := ZFC.hartogs_regular_l J (dj_core_zfc_l C hw) wo id' nu
    have du := (nu.2 d cd.1).mpr (ZF.exists_inclusionInjection W J (fun _ h => h))
    have lim := (KP.kp_limit_image_l l k Subtype.val im.inj im.full).mp reg.isLimitOrdinal
    have big : ¬ M.CardinalLessOrEqual I u.val μ := by
      rintro ⟨_,f⟩
      obtainₛ _,inc := ⟪δ ↪ u.val⟫ using I via (lim.1.transitive δ du)
      exact hd.not_cardinalLessOrEqual k (ZF.exists_compositionInjection Z I inc f)
    exact .inr (g.trace wm _ _ su (Fc_high_d.of_bound_l I lim
      (fun _ => bad.bounded_l C hw lt reg big)))
  · exact (ZF.cardinal_not_le_member_l J W card dt ((nu.2 t card.1).mp gt)).elim

end YesMetaZFC.SetTheory.InnerModel
