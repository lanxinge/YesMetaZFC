import YesMetaZFC.SetTheory.Stationary.BadShell

/-! # 坏壳与实际端延伸的双向绝对性

目标内部的成员结构码重新构造并识别，完整初等性复用成员满包含定理。
所有候选扩壳 Y⊆U 与计数图均由同一低秩窗口覆盖；保护层的相对历史恢复真实 Vβ。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF) {N : M.Domain}
  (trans : M.TransitiveSet N) (nn : Nonempty {x // M.mem x N})
  (native : (rt_model_l N nn).Models ZF)
local_alias "𝒩" => rt_model_l N nn
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
local_alias "J" => kp_pair_l (ZF.modelsKP native)
include trans native

/-- 初等性比较覆盖全部内部公式及赋值，而非只覆盖外部标准公式。 -/
theorem bh_elem_native_l (w U Z : (𝒩).Domain) (hω : M.IsOmega w.val) :
    Bh_elem_d J w U Z ↔ Bh_elem_d I w.val U.val Z.val := by
  have full (a : (𝒩).Domain) y : M.mem y a.val ↔ ∃ b : (𝒩).Domain, (𝒩).mem b a ∧ b.val = y :=
    ⟨fun h => ⟨⟨y,trans a.val a.property y h⟩,h,rfl⟩,fun ⟨b,h,eq⟩ => eq ▸ h⟩
  have inj : Function.Injective (fun a : (𝒩).Domain => a.val) := fun _ _ h => Subtype.ext h
  have hw := rt_omega_l trans nn hZF.1 w hω
  constructor
  · rintro ⟨c,R,d,S,model,sub,elem⟩
    exact_pack ⟨c.val,R.val,d.val,S.val,
      image_smem_l Subtype.val inj full (ZF.modelsKP native) (ZF.modelsKP hZF) model,
      image_ssub_l Subtype.val inj full (ZF.modelsKP native) (ZF.modelsKP hZF) sub,
      (image_selem_iff_l Subtype.val inj full native hZF hw hω sub).mp elem⟩
  · rintro ⟨c,R,d,S,model,sub,elem⟩
    obtain_dep ⟨a,Q,b,T,ma,sb,eb,_,_⟩ := rt_selem_recover_l hZF trans nn native hω
      w.property U.property Z.property model sub elem
    exact_pack ⟨a,Q,b,T,ma,sb,eb⟩

variable {ℓ V : M.Domain} (limit : M.IsLimitOrdinal ℓ)
  (rank : V_d (kp_pair_l (ZF.modelsKP hZF)) ℓ V) (cover : M.MemberSubset V N)
include limit rank cover

/-- 实际可数初等捕获端延伸在同一窗口中双向存在。 -/
theorem bh_extension_native_l (w k K U E Z : (𝒩).Domain)
    (hω : M.IsOmega w.val) (hwV : M.mem w.val V) (hk : M.IsOrdinal k.val)
    (hkV : M.mem k.val V) (hUV : M.mem U.val V) :
    Bh_extension_d J w k K U E Z ↔ Bh_extension_d I w.val k.val K.val U.val E.val Z.val := by
  have count (Y : (𝒩).Domain) (yu : M.MemberSubset Y.val U.val) :
      (𝒩).CardinalLessOrEqual J Y w ↔ M.CardinalLessOrEqual I Y.val w.val := by
    let ρ : Env 𝒩 2 := ⟨Fin.cases Y (fun _ => w),fun _ => w⟩
    exact (Formula.satisfies_cardinalLessOrEqual_iff J native.1 ρ .newest (.bound 1)).symm.trans
      (cw_countable_absolute_l hZF limit rank cover trans nn ρ .newest (.bound 1)
        (v_subset_mem_l I rank hUV yu) hwV)
  have capture (Y : (𝒩).Domain) : Ch_capture_d E Y ↔ Ch_capture_d E.val Y.val := by
    let ρ : Env 𝒩 2 := ⟨Fin.cases Y (fun _ => E),fun _ => E⟩
    exact (ch_capture_sat_l ρ (.bound 1) .newest).symm.trans
      ((rt_model_delta_l trans nn (ch_capture_delta_l (.bound 1) .newest) ρ).trans (ch_capture_sat_l ..))
  have endTrace (P Y : (𝒩).Domain) : Ch_end_d K P Z Y ↔ Ch_end_d K.val P.val Z.val Y.val := by
    let ρ : Env 𝒩 4 := ⟨Fin.cases Y (Fin.cases Z (Fin.cases P (fun _ => K))),fun _ => K⟩
    exact (ch_end_sat_l ρ (.bound 3) (.bound 2) (.bound 1) .newest).symm.trans
      ((rt_model_delta_l trans nn (ch_end_delta_l (.bound 3) (.bound 2) (.bound 1) .newest) ρ).trans (ch_end_sat_l ..))
  have kℓ := ZF.v_ordinal_height_l hZF rank hk hkV
  have lowRank (β P : (𝒩).Domain) (hβ : M.mem β.val k.val) :
      V_d J β P ↔ V_d I β.val P.val := by
    let ρ : Env 𝒩 2 := ⟨Fin.cases P (fun _ => β),fun _ => β⟩
    exact (v_sigma_sat_l (ZF.modelsKP native) ρ (.bound 1) .newest).symm.trans
      (cw_rank_absolute_l hZF limit rank cover trans nn ρ (.bound 1) .newest
        (limit.1.transitive k.val kℓ β.val hβ))
  constructor
  · rintro ⟨Y,elem,small,sub,cap,β,P,hβ,hP,ending⟩
    have ey := (bh_elem_native_l hZF trans nn native w U Y hω).mp elem
    exact_pack ⟨Y.val,ey,(count Y (ey.subset_l I)).mp small,(rt_member_subset_l trans nn Z Y).mp sub,
      (capture Y).mp cap,β.val,P.val,hβ,(lowRank β P hβ).mp hP,(endTrace P Y).mp ending⟩
  · rintro ⟨Y,elem,small,sub,cap,β,P,hβ,hP,ending⟩
    have hY := cover Y (v_subset_mem_l I rank hUV (elem.subset_l I))
    have hβN := trans k.val k.property β hβ
    have hPN := cover P (ZF.v_mem_l I hZF hP rank (limit.1.transitive k.val kℓ β hβ))
    exact_pack ⟨⟨Y,hY⟩,(bh_elem_native_l hZF trans nn native w U ⟨Y,hY⟩ hω).mpr elem,
      (count ⟨Y,hY⟩ (elem.subset_l I)).mpr small,(rt_member_subset_l trans nn Z ⟨Y,hY⟩).mpr sub,
      (capture ⟨Y,hY⟩).mpr cap,⟨β,hβN⟩,⟨P,hPN⟩,hβ,(lowRank _ _ hβ).mpr hP,(endTrace _ _).mpr ending⟩

/-- 完整坏壳判据的绝对性，不把“不存在扩壳”误作向下绝对。 -/
theorem bh_bad_native_l (w k K U E Z : (𝒩).Domain)
    (hω : M.IsOmega w.val) (hwV : M.mem w.val V) (hk : M.IsOrdinal k.val)
    (hkV : M.mem k.val V) (hUV : M.mem U.val V) :
    Bh_bad_d J w k K U E Z ↔ Bh_bad_d I w.val k.val K.val U.val E.val Z.val := by
  unfold Bh_bad_d
  rw [bh_elem_native_l hZF trans nn native w U Z hω,
    bh_extension_native_l hZF trans nn native limit rank cover w k K U E Z hω hwV hk hkV hUV]
  apply and_congr_right
  intro elem
  apply and_congr_left
  intro _
  let ρ : Env 𝒩 2 := ⟨Fin.cases Z (fun _ => w),fun _ => w⟩
  exact (Formula.satisfies_cardinalLessOrEqual_iff J native.1 ρ .newest (.bound 1)).symm.trans
    (cw_countable_absolute_l hZF limit rank cover trans nn ρ .newest (.bound 1)
      (v_subset_mem_l I rank hUV (elem.subset_l I)) hwV)

/-- 原坏壳集合的全部成员相同；目标之外也没有漏掉的候选小壳。 -/
theorem bh_badset_native_l (w k K U E A : (𝒩).Domain)
    (hω : M.IsOmega w.val) (hwV : M.mem w.val V) (hk : M.IsOrdinal k.val)
    (hkV : M.mem k.val V) (hUV : M.mem U.val V) :
    Bh_badset_d J w k K U E A ↔ Bh_badset_d I w.val k.val K.val U.val E.val A.val := by
  have read (Z : (𝒩).Domain) :=
    bh_bad_native_l hZF trans nn native limit rank cover w k K U E Z hω hwV hk hkV hUV
  constructor
  · intro bad Z
    constructor
    · intro hZA
      exact (read ⟨Z,trans A.val A.property Z hZA⟩).mp ((bad _).mp hZA)
    · intro hz
      have hZN := cover Z (v_subset_mem_l I rank hUV (hz.1.subset_l I))
      exact (bad ⟨Z,hZN⟩).mpr ((read ⟨Z,hZN⟩).mpr hz)
  · intro bad Z
    exact (bad Z.val).trans (read Z).symm

end YesMetaZFC.SetTheory.Stationary
