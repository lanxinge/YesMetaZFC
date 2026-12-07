import YesMetaZFC.SetTheory.Stationary.BadShell
import YesMetaZFC.Model.SetTheory.Reflection.FinitaryHull
import YesMetaZFC.SetTheory.Stationary.BadShellAbsolute
import YesMetaZFC.SetTheory.Stationary.FullPredense

section _merged_0_FullCaptureTarget
/-! # 传递目标内的有界捕获壳

把旧像、捕获条件和它的精确交迹加入种子。在目标内部取同一 Skolem 图的
最小壳。任意背景闭壳仍包含该最小壳，因此取壳保留捕获交迹。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {N : M.Domain} (tr : M.TransitiveSet N) (nn : Nonempty {x // M.mem x N})
local_alias "𝒩" => rt_model_l (M := M) N nn
variable (C : (rt_model_l N nn).Models ZFC)
local_alias "Zₙ" => ZFC.models_zf_l C
local_alias "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))

include tr in
theorem ft_target_capture_l {X : M.Domain} {w U μ A E b t : (𝒩).Domain}
    (hw : M.IsOmega w.val) (inf : (𝒩).IsInfiniteCardinal J w μ)
    (au : (𝒩).MemberSubset A U) (ax : M.MemberSubset A.val X)
    (sa : (𝒩).CardinalLessOrEqual J A μ)
    (bu : (𝒩).mem b U) (be : (𝒩).mem b E) (bx : M.mem b.val X)
    (tu : (𝒩).MemberSubset t U) (tb : (𝒩).mem t b)
    (hit : Ch_hit_d b.val X t.val) (st : (𝒩).CardinalLessOrEqual J t μ)
    {e R u C₀ Q T D F : (𝒩).Domain} (model : Smem_d J e U R)
    (skolem : Ssk_d J w e U u C₀ Q T D F)
    (closed : Fc_closed_d I w.val T.val F.val X) :
    ∃ Y : (𝒩).Domain, Bh_elem_d J w U Y ∧ (𝒩).CardinalLessOrEqual J Y μ ∧
      (𝒩).MemberSubset A Y ∧ M.MemberSubset Y.val X ∧ Ch_capture_d E Y := by
  let K : (𝒩).Models KP := ZF.modelsKP Zₙ
  have wn := rt_omega_l tr nn Z.1 w hw
  obtain_dep ⟨o,_,ow⟩ := wn.1.1
  obtain_dep ⟨i,infw⟩ := inf.2
  obtain_dep ⟨n,nμ,_⟩ := infw.1.2.2 o ow
  obtain_dep ⟨B,one⟩ := KP.exists_singleton K b
  obtain_dep ⟨f,ff,_⟩ := ZF.exists_constantFunction Zₙ J (source := B) nμ
  have sb : (𝒩).CardinalLessOrEqual J B μ := ⟨f,ff,fun x y _ hx hy =>
    ((one x).mp (ff.input_mem_of_pairMember hx)).trans ((one y).mp (ff.input_mem_of_pairMember hy)).symm⟩
  obtain_dep ⟨L,lb⟩ := KP.exists_unionOfTwo K B t
  obtain_dep ⟨P,pa⟩ := KP.exists_unionOfTwo K A L
  have sml : (𝒩).CardinalLessOrEqual J P μ :=
    ZF.infinite_union_two_l J Zₙ wn inf sa (ZF.infinite_union_two_l J Zₙ wn inf sb st lb) pa
  have inU : (𝒩).MemberSubset P U := fun x hx => ((pa x).mp hx).elim (au x)
    (fun h => ((lb x).mp h).elim (fun hx => ((one x).mp hx).symm ▸ bu) (tu x))
  have inX : M.MemberSubset P.val X := by
    intro x hx
    let y : (𝒩).Domain := ⟨x,tr P.val P.property x hx⟩
    rcases (pa y).mp hx with hy | hy
    · exact ax x hy
    · rcases (lb y).mp hy with hb | ht
      · have eq : x = b.val := congrArg Subtype.val ((one y).mp hb)
        exact eq.symm ▸ bx
      · exact hit.1 x ht
  obtain_dep ⟨Y,hull,minimal⟩ := rt_fc_hull_l Z tr nn Zₙ w U T D F P hw skolem.graph inU
  obtain_dep ⟨j,jw⟩ := ZF.exists_identityBijection Zₙ J w
  obtain_dep ⟨g,gt⟩ := ZF.countable_product_l J Zₙ wn (scode_countable_l J Zₙ wn skolem.codes) ⟨j,jw.1⟩ skolem.labels
  have tm := ZF.exists_compositionInjection Zₙ J gt infw
  have size := mh_finitary_bound_l J C wn inf skolem.params skolem.domain skolem.graph tm sml hull
  have point := skolem.point_mem_l J Zₙ wn model.1 hull.2.2.1
  obtain_dep ⟨v,S,sub,elem⟩ := selem_of_skolem_l J Zₙ wn model.1 skolem.codes hull.2.1 point
    (skolem.closed_l J hull.2.1 hull.2.2.1)
  have yx := minimal X inX closed
  have ty : (𝒩).MemberSubset t Y := fun x hx => hull.1 x ((pa x).mpr (.inr ((lb x).mpr (.inr hx))))
  have by' := hull.1 b ((pa b).mpr (.inr ((lb b).mpr (.inl ((one b).mpr rfl)))))
  have hitY : Ch_hit_d b.val Y.val t.val := ⟨(rt_member_subset_l tr nn t Y).mp ty,hit.2.1,
    fun z hz x hx xy => hit.2.2 z hz x hx (yx x xy)⟩
  let ρ : Env (𝒩) 3 := ⟨Fin.cases t (Fin.cases Y (fun _ => b)),fun _ => b⟩
  have inside := (ch_hit_sat_l ρ (.bound 2) (.bound 1) .newest).mp
    ((rt_model_delta_l tr nn (ch_hit_delta_l (.bound 2) (.bound 1) .newest) ρ).mpr
      ((ch_hit_sat_l ..).mpr hitY))
  exact_pack ⟨Y,⟨e,R,v,S,model,sub,elem⟩,size,fun x hx => hull.1 x ((pa x).mpr (.inl hx)),yx,
    b,be,by',t,tb,inside⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_0_FullCaptureTarget

section _merged_1_FullSemiProper
/-! # 全塔反射中的小壳与端延伸

大小严格低于临界点的初等壳，可以由目标内稍大的初等壳捕获预稠密任务。
端延伸以一个实际秩初段保护旧迹。秩窗口覆盖全部候选壳、大小见证和秩历史。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u

section
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Fsp_small_d / fsp_small_m (κ X) in M using I :=
  ⟪∃ μ ∈ κ, st_card_le(X, μ)⟫

set_predicate Fsp_extend_d / fsp_extend_m (ω κ K U E X) in M using I :=
  ⟪∃ Y, Bh_elem_d(ω, U, Y) ∧ Fsp_small_d(κ, Y) ∧ X ⊆ Y ∧ Ch_capture_d(E, Y) ∧
    ∃ β P, β ∈ κ ∧ v_sat_l(β, P) ∧ Ch_end_d(K, P, X, Y)⟫

set_predicate Fsp_bad_d / fsp_bad_m (ω κ K U E X) in M using I :=
  ⟪Bh_elem_d(ω, U, X) ∧ Fsp_small_d(κ, X) ∧ κ ∈ X ∧ E ∈ X ∧ ¬ Fsp_extend_d(ω, κ, K, U, E, X)⟫

/-- 失败点在真实幂集中分离。 -/
theorem fsp_bad_exists_l (Z : M.Models ZF) (ω κ K U E : M.Domain) :
    ∃ B, ∀ X, M.mem X B ↔ Fsp_bad_d I ω κ K U E X := by
  obtain_dep ⟨P,power⟩ := ZF.exists_powerSet Z U
  let ρ : Env M 5 := ⟨fun i => [E,U,K,κ,ω].get i,fun _ => U⟩
  let φ : UnarySchema 5 :=
    {code := closedₛ (fsp_bad_m (𝒞 := 𝒞) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat X : φ.denote ρ X ↔ Fsp_bad_d I ω κ K U E X := readₛ fsp_bad_sat_l I Z.1 ..
  obtain_dep ⟨B,sep⟩ := ZF.separation_exists_d Z φ ρ P
  exact ⟨B,fun X => (sep X).trans ((and_congr_right fun _ => sat X).trans
    (and_iff_right_of_imp fun h => (power X).mpr (h.1.subset_l I)))⟩

end

variable {M : Structure.{u}} (hZF : M.Models ZF) {N : M.Domain}
  (trans : M.TransitiveSet N) (nn : Nonempty {x // M.mem x N})
  (native : (rt_model_l N nn).Models ZF)
local_alias "𝒩" => rt_model_l N nn
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
local_alias "J" => kp_pair_l (ZF.modelsKP native)
include trans native
variable {ℓ V : M.Domain} (limit : M.IsLimitOrdinal ℓ)
  (rank : V_d (kp_pair_l (ZF.modelsKP hZF)) ℓ V) (cover : M.MemberSubset V N)
include limit rank cover

theorem fsp_small_native_l (k X : (𝒩).Domain) (hk : M.mem k.val V) (hx : M.mem X.val V) :
    Fsp_small_d J k X ↔ Fsp_small_d I k.val X.val := by
  have read (μ : (𝒩).Domain) (hμ : M.mem μ.val k.val) := by
    let ρ : Env 𝒩 2 := ⟨Fin.cases X (fun _ => μ),fun _ => X⟩
    exact (Formula.satisfies_cardinalLessOrEqual_iff J native.1 ρ .newest (.bound 1)).symm.trans
      (cw_countable_absolute_l hZF limit rank cover trans nn ρ .newest (.bound 1) hx
        (v_transitive_l I rank k.val hk μ.val hμ))
  constructor
  · rintro ⟨μ,hμ,small⟩
    exact ⟨μ.val,hμ,(read μ hμ).mp small⟩
  · rintro ⟨μ,hμ,small⟩
    let μ' : (𝒩).Domain := ⟨μ,trans k.val k.property μ hμ⟩
    exact ⟨μ',hμ,(read μ' hμ).mpr small⟩

/-- 候选端延伸及大小见证在同一窗口中双向存在。 -/
theorem fsp_extend_native_l (w k K U E Z : (𝒩).Domain)
    (hω : M.IsOmega w.val) (hk : M.IsOrdinal k.val)
    (hkV : M.mem k.val V) (hUV : M.mem U.val V) :
    Fsp_extend_d J w k K U E Z ↔ Fsp_extend_d I w.val k.val K.val U.val E.val Z.val := by
  have count (Y : (𝒩).Domain) (yu : M.MemberSubset Y.val U.val) :=
    fsp_small_native_l hZF trans nn native limit rank cover k Y hkV (v_subset_mem_l I rank hUV yu)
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

/-- 临界点以下的候选壳及其端延伸都在同一秩窗口内可读。 -/
theorem fsp_bad_native_l (w k K U E Z : (𝒩).Domain)
    (hω : M.IsOmega w.val) (hk : M.IsOrdinal k.val)
    (hkV : M.mem k.val V) (hUV : M.mem U.val V) :
    Fsp_bad_d J w k K U E Z ↔ Fsp_bad_d I w.val k.val K.val U.val E.val Z.val := by
  unfold Fsp_bad_d
  rw [bh_elem_native_l hZF trans nn native w U Z hω,
    fsp_extend_native_l hZF trans nn native limit rank cover w k K U E Z hω hk hkV hUV]
  apply and_congr_right
  intro elem
  apply and_congr_left
  intro _
  exact fsp_small_native_l hZF trans nn native limit rank cover k Z hkV
    (v_subset_mem_l I rank hUV (elem.subset_l I))

end YesMetaZFC.SetTheory.Stationary
end _merged_1_FullSemiProper

section _merged_2_FullSemiProperReflection
/-! # Woodin 强嵌入反驳全塔平稳坏壳 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem fsp_bad_incompatible_l
    {ω δ κ μ L V R A W N S B i k K K' E E' U D S₀ b c : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (lim : M.IsLimitOrdinal δ) (rank : V_d I δ V)
    (κδ : M.mem κ δ) (rk : V_d I κ K) (meas : Measurable_d I κ)
    (κμ : M.mem κ μ) (mμ : Measurable_d I μ) (rμ : V_d I μ U)
    (μL : M.mem μ L) (κL : M.mem κ L) (rl : M.IsLimitOrdinal L) (rW : V_d I L W)
    (h : Wd_closed_strength_d Z ω κ L V R A W N S B i k)
    {P : M.Domain} (pow : M.IsPowerSetOf P K) (eK : M.MemberSubset E K)
    (stat : Fs_stationary_d I ω P S₀ D) (bad : ∀ X, M.mem X D → Fsp_bad_d I ω κ K P E X)
    (ik : Rd_entry_d K K' i) (ie : Rd_entry_d E E' i) (bE : M.mem b E') (bμ : M.mem b U)
    (hc : Ft_cond_d I ω V c) (cd : Ft_le_d c D) (cb : Ft_le_d c b) : False := by
  let Q := ZF.modelsKP Z
  have vt := v_transitive_l I rank
  have nt := h.transitive
  have wκ := ed_critical_omega_l I Z hw h.embedding vt nt h.critical
  have wμ := (mμ.1.1).transitive κ κμ ω wκ
  have κW := ZF.v_ordinal_mem_l I Z rW κL
  have μW := ZF.v_ordinal_mem_l I Z rW μL
  have kV := ZF.v_mem_l I Z rk rank κδ
  have pV := v_power_mem_l I rank lim kV pow
  have eV := v_subset_mem_l I rank kV eK
  have wV := ZF.v_ordinal_mem_l I Z rank wδ
  have κV := ZF.v_ordinal_mem_l I Z rank κδ
  have kp : M.MemberSubset K P := fun x hx => (pow x).mpr (v_transitive_l I rk x hx)
  obtain_dep ⟨_,_,mx,mn,map,zx,zn⟩ := h.models
  obtain_dep ⟨P',pn,ip⟩ := map.1.1.2.2 P pV
  have k'n := map.1.1.output_mem_of_pairMember ik
  have e'n := map.1.1.output_mem_of_pairMember ie
  have kp' := (map.subset_l Z hw vt nt mx mn ik ip).mp kp
  have bK' := (map.subset_l Z hw vt nt mx mn ie ik).mp eK b bE
  have bW := ZF.v_mono_l I Z rμ rW (rl.1.transitive μ μL) b bμ
  have sn : Nonempty {x // M.mem x N} := ⟨⟨ω,h.omega_mem⟩⟩
  let N₀ := rt_model_l N sn
  have nC := zn.membership_l I Z hw mn sn
  let nZ := ZFC.models_zf_l nC
  let J := kp_pair_l (ZF.modelsKP nZ)
  let w : N₀.Domain := ⟨ω,h.omega_mem⟩
  have wn := rt_omega_l nt sn Z.1 w hw
  let p : N₀.Domain := ⟨P',pn⟩
  let u : N₀.Domain := ⟨μ,h.cover μ μW⟩
  let b' : N₀.Domain := ⟨b,h.cover b bW⟩
  let e' : N₀.Domain := ⟨E',e'n⟩
  have injRead (f A B : N₀.Domain) :
      N₀.IsSetInjectionFromTo J f A B ↔ M.IsSetInjectionFromTo I f.val A.val B.val := by
    let ρ : Env N₀ 3 := ⟨Fin.cases f (Fin.cases A (fun _ => B)),fun _ => f⟩
    exact (Formula.satisfies_isInjectionFromTo_iff J nZ.1 ρ .newest (.bound 1) (.bound 2)).symm.trans
      (rt_injection_formula_l nt sn Z.1 (KP.exists_pair Q) ρ .newest (.bound 1) (.bound 2))
  have cardinal : N₀.IsCardinal J u := by
    let ρ : Env N₀ 1 := ⟨fun _ => u,fun _ => u⟩
    exact (Formula.satisfies_isCardinal_iff J nZ.1 ρ .newest).mp
      (rt_cardinal_formula_l Q nt sn ρ .newest mμ.1)
  have inf : N₀.IsInfiniteCardinal J w u :=
    ⟨cardinal,ZF.exists_inclusionInjection nZ J (fun x hx => mμ.1.1.transitive ω wμ x.val hx)⟩
  have bp : N₀.mem b' p := kp' b bK'
  obtain_dep ⟨d,T,m,r⟩ := smdl_membership_l J nZ ⟨b',bp⟩
  have model : Smem_d J d p T := ⟨m,r⟩
  obtain_dep ⟨z,C₀,Q₀,T₀,D₀,F₀,skolem⟩ := ssk_exists_l J nC wn d m.2.1
  obtain_dep ⟨j,jw⟩ := ZF.exists_identityBijection nZ J w
  obtain_dep ⟨f,ft⟩ := ZF.countable_product_l J nZ wn (scode_countable_l J nZ wn skolem.codes) ⟨j,jw.1⟩ skolem.labels
  have label : M.CardinalLessOrEqual I T₀.val ω := ⟨f.val,(injRead f T₀ w).mp ft⟩
  -- 原全塔共同加强选出一个包含嵌入图与目标 Skolem 图的大壳。
  obtain_dep ⟨_,Y,S₁,yc,sc⟩ := hc
  let v : Fin 5 → M.Domain := fun n => [ω,i,T₀.val,F₀.val,b].get n
  obtain_dep ⟨A₀,finite,a₀⟩ := ZF.finite_params_l I Z hw v
  obtain ⟨A₁,add⟩ := KP.exists_insert Q A₀ Y
  obtain_dep ⟨χ,H,rχ,wχ,hH,aH⟩ := ZFC.h_cover_l I C hw A₁
  have ht := ZF.h_transitive_l I Z hH
  have va n : M.mem (v n) A₁ := (add _).mpr (.inl ((a₀ _).mpr ⟨n,rfl⟩))
  have yH := ht A₁ aH Y ((add Y).mpr (.inr rfl))
  have wH := ht A₁ aH ω (va 0)
  obtain_dep ⟨l,Rh,mh,rh⟩ := smdl_membership_l I Z ⟨ω,wH⟩
  have source : Smem_d I l H Rh := ⟨mh,rh⟩
  have infχ : M.IsInfiniteCardinal I ω χ :=
    ⟨rχ.isCardinal,ZF.exists_inclusionInjection Z I (rχ.isCardinal.1.transitive ω wχ)⟩
  obtain_dep ⟨ν,hν,g,gy⟩ := ZF.hmem_size_l I Z ((hH Y).mp yH)
  obtain_dep ⟨X,m₀,R₀,sx,ex,seed,_,x,xc,xY⟩ := mh_stationary_initial_l I C hw infχ mh
    (ht A₁ aH) (ZF.countable_insert_l I Z hw (ZF.finite_countable_l I Z hw finite) add) (ht Y yH)
    (fun t tc => by
      obtain_dep ⟨a,ha⟩ := ZF.exists_inclusionInjection Z I (sc.2.1 t tc)
      obtain_dep ⟨b,hb⟩ := ZF.exists_inclusionInjection Z I (rχ.isCardinal.1.transitive ν hν)
      obtain_dep ⟨q,hq⟩ := ZF.exists_compositionInjection Z I ha gy
      exact ZF.exists_compositionInjection Z I hq hb) sc
  have hx₀ := seed _ (va 0)
  have hxi := seed _ (va 1)
  have hxT := seed _ (va 2)
  have hxF := seed _ (va 3)
  have hxb := seed _ (va 4)
  obtain_dep ⟨Yb,ud⟩ := KP.exists_union Q b
  have pd := stat.union_l I Z hw
  obtain_dep ⟨X₀,x₀,xp⟩ := (ft_le_read_l Z.1 yc pd cd).2 x xc
  obtain_dep ⟨t,tb,xt⟩ := (ft_le_read_l Z.1 yc ud cb).2 x xc
  have zp := Sp_inter_d.comp_l ((ft_le_read_l Z.1 yc pd cd).1) xY xp
  have tbX := Sp_inter_d.comp_l ((ft_le_read_l Z.1 yc ud cb).1) xY xt
  have hit : Ch_hit_d b X t := ⟨fun y hy => ((tbX y).mp hy).1,fun y hy => (ud y).mp ((tbX y).mp hy).2,
    fun q hq y hy yX => (tbX y).mpr ⟨yX,(ud y).mpr ⟨q,hq,hy⟩⟩⟩
  have tμ := v_transitive_l I rμ b bμ t tb
  have tW := ZF.v_mono_l I Z rμ rW (rl.1.transitive μ μL) t tμ
  let t' : N₀.Domain := ⟨t,h.cover t tW⟩
  have sizeU := ZFC.inaccessible_hereditary_l I C hw wμ (mμ.regular_l I Z) (mμ.strong_limit_l I C) rμ
  obtain_dep ⟨ζ,ζμ,l,lt⟩ := ZF.hmem_size_l I Z ((sizeU t).mp tμ)
  obtain_dep ⟨q,hq⟩ := ZF.exists_inclusionInjection Z I (mμ.1.1.transitive ζ ζμ)
  obtain_dep ⟨g,gt⟩ := ZF.exists_compositionInjection Z I lt hq
  have gW := cw_function_rank_l Z rl rW tW μW gt.1
  have smallt : N₀.CardinalLessOrEqual J t' u := ⟨⟨g,h.cover g gW⟩,(injRead _ t' u).mpr gt⟩
  -- 原坏壳小于临界点，因此目标中的整个像留在大壳内。
  have xP : M.MemberSubset X₀ P := fun y hy => ((zp y).mp hy).2
  have xV := v_subset_mem_l I rank pV xP
  obtain_dep ⟨X₁,xn,iz⟩ := map.1.1.2.2 X₀ xV
  obtain_dep ⟨η,ηκ,small⟩ := (bad X₀ x₀).2.1
  obtain_dep ⟨s,sn',si,points,low⟩ := h.small_low_trace_l Z hw rank lim rW rl κL rk ik ηκ xV small iz
  have ηW := v_transitive_l I rW κ κW η ηκ
  let v' : N₀.Domain := ⟨η,h.cover η ηW⟩
  let x' : N₀.Domain := ⟨X₁,xn⟩
  obtain_dep ⟨z,hz⟩ := ZF.exists_inclusionInjection nZ J
    (source := v') (target := u) (fun y hy => mμ.1.1.transitive η (mμ.1.1.transitive κ κμ η ηκ) y.val hy)
  have smallx : N₀.CardinalLessOrEqual J x' u := ZF.exists_compositionInjection nZ J
    ((injRead ⟨s,sn'⟩ x' v').mpr si) hz
  have xx : M.MemberSubset X₁ X := by
    intro y hy
    obtain_dep ⟨z,hz,zy⟩ := (points y).mp hy
    exact mh_function_value_mem_l Z hw ht source sx ex hxi ((zp z).mp hz).1
      (fn0_of_function_l Q map.1.1) zy
  have xp' := (map.subset_l Z hw vt nt mx mn iz ip).mp xP
  have tp' : N₀.MemberSubset t' p := fun y hy => kp' y.val
    (h.image_cover_l Z hw rank lim rW rk ik y.val (v_transitive_l I rW t tW y.val hy))
  have cf := ch_skolem_closed_l C hw rχ wχ hH source sx ex hx₀ hxT hxF label
    ((rt_fn_l nt sn Z.1 D₀ p F₀).mp (fn0_of_function_l (ZF.modelsKP nZ) skolem.graph))
  obtain_dep ⟨Y',ey,sy,xy,yX,cap⟩ := ft_target_capture_l Z nt sn nC (w := w) (U := p) (E := e') (b := b') (t := t') hw inf
    ((rt_member_subset_l nt sn x' p).mpr xp') xx smallx (kp' b bK') bE hxb tp' tb hit smallt model skolem cf
  obtain ⟨C₁,cut⟩ := KP.intersection_exists_d Q X₀ K
  obtain_dep ⟨i,ii⟩ := ZF.exists_inclusionInjection Z I (fun y hy => ((cut y).mp hy).1)
  obtain_dep ⟨j,jj⟩ := small
  obtain_dep ⟨f,ff⟩ := ZF.exists_identityBijection Z I C₁
  obtain_dep ⟨β,H₀,hββ,rH₀,fH₀⟩ := ZF.v_small_range_l Z (meas.regular_l I Z) ηκ
    (ZF.exists_compositionInjection Z I ii jj) rk (ff.1.1.mono_target_l I (fun y hy => ((cut y).mp hy).2))
  have bound y (hy : M.mem y X₀) (hk : M.mem y K) : M.mem y H₀ := by
    obtain_dep ⟨x,_,xy⟩ := ff.2 y ((cut y).mpr ⟨hy,hk⟩)
    exact fH₀.output_mem_of_pairMember xy
  have subH := v_transitive_l I rk H₀ (ZF.v_mem_l I Z rH₀ rk hββ)
  have ending : Ch_end_d K' H₀ X₁ Y'.val := by
    refine ⟨fun x hy hx => ?_,fun x hx hk => ?_⟩
    · have hk := subH x hx
      exact (low x).mpr ⟨(zp x).mpr ⟨yX x hy,kp x hk⟩,hk⟩
    · have old := (low x).mp ⟨hx,hk⟩
      exact ⟨xy ⟨x,nt X₁ xn x hx⟩ hx,bound x old.1 old.2⟩
  -- 源端坏性沿初等图被否定，保护层与捕获都在同一个目标中。
  let nv : Nonempty {x // M.mem x V} := ⟨⟨ω,wV⟩⟩
  let V₀ := rt_model_l V nv
  have vz := ZFC.models_zf_l (zx.membership_l I Z hw mx nv)
  let J₀ := kp_pair_l (ZF.modelsKP vz)
  let o : V₀.Domain := ⟨ω,wV⟩
  let k₀ : V₀.Domain := ⟨κ,κV⟩
  let K₀ : V₀.Domain := ⟨K,kV⟩
  let P₀ : V₀.Domain := ⟨P,pV⟩
  let E₀ : V₀.Domain := ⟨E,eV⟩
  let z₀ : V₀.Domain := ⟨X₀,xV⟩
  let k' : N₀.Domain := ⟨k,map.1.1.output_mem_of_pairMember h.critical.image⟩
  let K'' : N₀.Domain := ⟨K',k'n⟩
  let φ : Formula 1 6 := fsp_bad_m (𝒞 := kpair_convention_l)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  let ρ : Env V₀ 6 := ⟨Fin.cases z₀ (Fin.cases E₀ (Fin.cases P₀ (Fin.cases K₀ (Fin.cases k₀ (fun _ => o))))),fun _ => z₀⟩
  let σ : Env N₀ 6 := ⟨Fin.cases x' (Fin.cases e' (Fin.cases p (Fin.cases K'' (Fin.cases k' (fun _ => w))))),fun _ => x'⟩
  have raw := (fsp_bad_native_l Z vt nv vz lim rank (fun _ h => h) o k₀ K₀ P₀ E₀ z₀
    hw h.critical.ordinal κV pV).mpr (bad X₀ x₀)
  have moved := (smem_formula_l I mx nv φ ρ).trans
    ((smap_source_l I Z hw mx.1 mn.1 map φ (by simp -implicitDefEqProofs [φ]) ⟨ρ.bound,ρ.free⟩ ⟨σ.bound,σ.free⟩
      (Fin.cases iz (Fin.cases ie (Fin.cases ip (Fin.cases ik (Fin.cases h.critical.image
        (fun _ => h.critical.fixed ω wκ))))))).trans (smem_formula_l I mn sn φ σ).symm)
  have bad' := (fsp_bad_sat_l J nZ.1 σ _ _ _ _ _ _).mp (moved.mp ((fsp_bad_sat_l J₀ vz.1 ρ _ _ _ _ _ _).mpr raw))
  apply bad'.2.2.2.2
  have βL := rl.1.transitive κ κL β hββ
  let β' : N₀.Domain := ⟨β,h.cover β (ZF.v_ordinal_mem_l I Z rW βL)⟩
  let H' : N₀.Domain := ⟨H₀,h.cover H₀ (ZF.v_mem_l I Z rH₀ rW βL)⟩
  let υ : Env N₀ 2 := ⟨Fin.cases H' (fun _ => β'),fun _ => H'⟩
  have rank' := (v_sigma_sat_l (ZF.modelsKP nZ) υ (.bound 1) .newest).mp
    ((cw_rank_absolute_l Z rl rW h.cover nt sn υ (.bound 1) .newest βL).mpr rH₀)
  let ψ : Env N₀ 4 := ⟨Fin.cases Y' (Fin.cases x' (Fin.cases H' (fun _ => K''))),fun _ => Y'⟩
  have end' := (ch_end_sat_l ψ (.bound 3) (.bound 2) (.bound 1) .newest).mp
    ((rt_model_delta_l nt sn (ch_end_delta_l (.bound 3) (.bound 2) (.bound 1) .newest) ψ).mpr
      ((ch_end_sat_l ..).mpr ending))
  exact_pack ⟨Y',ey,⟨u,h.above μ μL,sy⟩,xy,cap,β',H',h.above β βL,rank',end'⟩

/-- 一个可任意提高的临界点上，临界点以下的每个预稠密任务都有实际闭包见证。 -/
theorem ft_woodin_semiproper_l {ω δ V F J a : M.Domain} (hw : M.IsOmega ω)
    (wd : Woodin_d I δ) (rank : V_d I δ V) (ha : M.mem a V)
    (rows : M.IsSetFunctionFromTo I F δ J)
    (tasks : ∀ n D, Rd_entry_d n D F → Ft_predense_d I ω V D) :
    ∃ κ K, M.mem κ δ ∧ Measurable_d I κ ∧ V_d I κ K ∧ M.mem a K ∧
      ∀ n D, M.mem n κ → Rd_entry_d n D F → ∃ U E S G, Sp_inter_d D K E ∧
        M.IsPowerSetOf U K ∧ Fseq_space_d I ω U S ∧ M.IsSetFunctionFromTo I G S U ∧
        ∀ X, Bh_elem_d I ω U X → Fsp_small_d I κ X → M.mem κ X → M.mem E X →
          Fs_closed_d I ω G X → Fsp_extend_d I ω κ K U E X := by
  classical
  obtain_dep ⟨κ,K,A,hκ,meas,rK,haK,family⟩ := ft_woodin_rows_l C hw wd rank ha rows
  have original := wd
  obtain_dep ⟨w,_,ho,hwδ,reg,_,_,_⟩ := wd
  have eq : w = ω := Z.1.eq_of_same_members w ω (fun x => ⟨ho.2 ω hw.1 x,hw.2 w ho.1 x⟩)
  subst w
  let Q := ZF.modelsKP Z
  have lim := reg.isLimitOrdinal
  have kV := ZF.v_mem_l I Z rK rank hκ
  have κV := ZF.v_ordinal_mem_l I Z rank hκ
  refine_pack ⟨κ,K,hκ,meas,rK,haK,fun n D hnk nd => ?_⟩
  obtain_dep ⟨U,pow⟩ := ZF.exists_powerSet Z K
  obtain_dep ⟨E,cut⟩ := sp_inter_exists_l Q D K
  obtain_dep ⟨B,bad⟩ := fsp_bad_exists_l I Z ω κ K U E
  obtain_dep ⟨S,space⟩ := ZF.fseq_space_exists_l I Z hw U
  have eK : M.MemberSubset E K := fun x hx => ((cut x).mp hx).1
  have uV := v_power_mem_l I rank lim kV pow
  have eV := v_subset_mem_l I rank kV eK
  obtain_dep ⟨P,power⟩ := ZF.exists_powerSet Z U
  have sub : ∀ X, M.mem X B → M.MemberSubset X U :=
    fun X hX => ((bad X).mp hX).1.subset_l I
  have bV := v_subset_mem_l I rank (v_power_mem_l I rank lim uV power)
    (fun X hX => (power X).mpr (sub X hX))
  have nonstationary : ¬ Fs_stationary_d I ω U S B := by
    intro stat
    obtain_dep ⟨b,bd,hb,c,hc,cb,bc⟩ := tasks n D nd B ⟨bV,U,S,stat.union_l I Z hw,stat⟩
    obtain_dep ⟨ξ,T,hξ,rT,bt⟩ := ZF.v_list_bound_l I Z rank lim [b,κ] (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · exact hb.1
      · exact κV)
    -- 取一个高于临界点和捕获条件的可测层，统一界定目标的两份种子。
    obtain_dep ⟨μ,ξμ,μδ,mμ⟩ := woodin_measurable_above_l I Z original hξ
    have rμo := mμ.1.1
    have κξ := ZF.v_ordinal_height_l Z rT meas.1.1 (bt κ (by simp))
    have κμ := rμo.transitive ξ ξμ κ κξ
    obtain ⟨Vμ,rμ⟩ := ZF.v_exists_l I Z rμo
    have bμ := ZF.v_mono_l I Z rT rμ (rμo.transitive ξ ξμ) b (bt b (by simp))
    obtain_dep ⟨L,R,W,N,T,C₀,i,k,Lδ,κL,μL,regL,rW,h,read⟩ := family μ μδ
    obtain_dep ⟨_,_,_,_,map,_,_⟩ := h.models
    obtain_dep ⟨K',_,ik⟩ := map.1.1.2.2 K kV
    obtain_dep ⟨E',_,ie⟩ := map.1.1.2.2 E eV
    have bW := ZF.v_mono_l I Z rμ rW (regL.isLimitOrdinal.1.transitive μ μL) b bμ
    have bE := (read n D E K' E' hnk nd cut ik ie b bW).mp bd
    exact fsp_bad_incompatible_l C hw hwδ lim rank hκ rK meas κμ mμ rμ μL κL regL.isLimitOrdinal rW h
      pow eK stat (fun X => (bad X).mp) ik ie bE bμ hc cb bc
  obtain_dep ⟨g,gf,_⟩ := ZF.exists_constantFunction Z I (source := S) ((pow K).mpr (fun _ h => h))
  have avoid : ∃ G, M.IsSetFunctionFromTo I G S U ∧ ∀ X, M.mem X B → ¬ Fs_closed_d I ω G X := by
    apply Classical.byContradiction
    intro no
    have meet G (fn : M.IsSetFunctionFromTo I G S U) : ∃ X, M.mem X B ∧ Fs_closed_d I ω G X := by
      apply Classical.byContradiction
      intro none
      exact no ⟨G,fn,fun X hx h => none ⟨X,hx,h⟩⟩
    exact nonstationary ⟨space,sub,(meet g gf).imp (fun _ h => h.1),meet⟩
  obtain_dep ⟨G,fn,avoid⟩ := avoid
  refine_pack ⟨U,E,S,G,cut,pow,space,fn,fun X elem small hk he closed => ?_⟩
  exact Classical.byContradiction (fun no => avoid X ((bad X).mpr ⟨elem,small,hk,he,no⟩) closed)

end YesMetaZFC.SetTheory.Stationary
end _merged_2_FullSemiProperReflection
