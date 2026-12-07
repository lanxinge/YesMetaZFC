import YesMetaZFC.SetTheory.Stationary.BadShellWindow
import YesMetaZFC.SetTheory.Stationary.CountableCompatibleInitial
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.FullyJonssonEnvironment

/-! # 同一初等图中的坏壳反证

源端的真实坏壳先用窗口绝对性读入实际 Vδ，再沿原图搬运。
ST8 构造的目标内可数初等捕获端延伸与这个坏壳断言直接矛盾。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 源端坏壳沿同一图成为目标内部坏壳，源端正确性由实际秩窗口证明。 -/
theorem bh_bad_image_l {ω δ κ L V R A V₀ N S B i κ' K U E Z K' U' E' Z' : M.Domain}
    (hω : M.IsOmega ω) (rank : V_d I δ V) (limit : M.IsLimitOrdinal δ)
    (strong : Wd_closed_strength_d hZF ω κ L V R A V₀ N S B i κ')
    (rankK : V_d I κ K) (power : M.IsPowerSetOf U K) (subE : M.MemberSubset E K)
    (bad : Bh_bad_d I ω κ K U E Z) (ik : Rd_entry_d K K' i) (iu : Rd_entry_d U U' i)
    (ie : Rd_entry_d E E' i) (iz : Rd_entry_d Z Z' i) :
    Rr_truth_d I (n := 5) N S
      (bh_bad_m (𝒞 := kpair_convention_l) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
      (Fin.cases Z' (Fin.cases E' (Fin.cases U' (Fin.cases K' (Fin.cases κ' (fun _ => ω)))))) := by
  obtain_dep ⟨c,d,mv,mn,map,zv,_⟩ := strong.models
  have vt := v_transitive_l I rank
  have hwκ := ed_critical_omega_l I hZF hω strong.embedding vt strong.transitive strong.critical
  have hwV := vt κ strong.critical.source ω hwκ
  have hkδ := ZF.v_ordinal_height_l hZF rank strong.critical.ordinal strong.critical.source
  have hKV := ZF.v_mem_l I hZF rankK rank hkδ
  have hUV := v_power_mem_l I rank limit hKV power
  have hEV := v_subset_mem_l I rank hKV subE
  have hZV := v_subset_mem_l I rank hUV (bad.1.subset_l I)
  let nv : Nonempty {x // M.mem x V} := ⟨⟨ω,hwV⟩⟩
  let 𝒱 := rt_model_l V nv
  have source := ZFC.models_zf_l (zv.membership_l I hZF hω mv nv)
  let J := kp_pair_l (ZF.modelsKP source)
  let w : (𝒱).Domain := ⟨ω,hwV⟩
  let k : (𝒱).Domain := ⟨κ,strong.critical.source⟩
  let v : (𝒱).Domain := ⟨K,hKV⟩
  let u : (𝒱).Domain := ⟨U,hUV⟩
  let e : (𝒱).Domain := ⟨E,hEV⟩
  let z : (𝒱).Domain := ⟨Z,hZV⟩
  have inside := (bh_bad_native_l hZF vt nv source limit rank (fun _ h => h) w k v u e z
    hω hwV strong.critical.ordinal strong.critical.source hUV).mpr bad
  let φ : Formula 1 6 := bh_bad_m (𝒞 := kpair_convention_l)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  let ρ : Env 𝒱 6 := ⟨Fin.cases z (Fin.cases e (Fin.cases u (Fin.cases v (Fin.cases k (fun _ => w))))),fun _ => z⟩
  have truth : Formula.satisfies ρ φ := (bh_bad_sat_l J source.1 ρ _ _ _ _ _ _).mpr inside
  have rr := (rr_truth_native_l I mv.1.2.1 φ (by simp -implicitDefEqProofs [φ]) ρ.bound).mpr
    ((smem_formula_l I mv nv φ ρ).mp truth)
  have values : (fun j => (ρ.bound j).val) =
      Fin.cases Z (Fin.cases E (Fin.cases U (Fin.cases K (Fin.cases κ (fun _ => ω))))) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))))
  rw [values] at rr
  exact rr.map_l I hZF hω mv.1 mn.1 map (by simp -implicitDefEqProofs [φ])
    (Fin.cases iz (Fin.cases ie (Fin.cases iu (Fin.cases ik (Fin.cases strong.critical.image
      (fun _ => map.omega_l I hZF hω vt strong.transitive mv mn hwV))))))

end YesMetaZFC.SetTheory.Stationary

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

/-- ST8 实际产生的端延伸直接反驳同一图所搬运的坏壳断言。 -/
theorem bh_target_contradiction_l {ω χ H c R X d S δ κ L V R₀ A₀ V₀ N S₀ B₀ i κ' : M.Domain}
    (hω : M.IsOmega ω) (regular : M.IsRegularCardinal I χ) (above : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (hwX : M.mem ω X) (smallX : M.CardinalLessOrEqual I X ω)
    (strong : Wd_closed_strength_d Z₀ ω κ L V R₀ A₀ V₀ N S₀ B₀ i κ')
    (rank : V_d I δ V) (limit : M.IsLimitOrdinal δ)
    (rankV : V_d I L V₀) (limitL : M.IsLimitOrdinal L) (hκL : M.mem κ L)
    {K U U' Z q e T u C Q D F G b t E E' : M.Domain}
    (rankK : V_d I κ K) (power : M.IsPowerSetOf U K) (imageU : Rd_entry_d U U' i)
    (subE : M.MemberSubset E K) (imageE : Rd_entry_d E E' i)
    (trace : Sp_inter_d U X Z) (bad : Bh_bad_d I ω κ K U E Z)
    (restrict : M.IsRestrictionOf I q i U) (hqX : M.mem q X)
    (target : Smem_d I e U' T) (skolem : Ssk_d I ω e U' u C Q D F G)
    (hDX : M.mem D X) (hGX : M.mem G X) (hbU : M.mem b U') (hbX : M.mem b X)
    (htb : M.mem t b) (hit : Ch_hit_d b X t) (hbE : M.mem b E') : False := by
  obtain_dep ⟨_,_,mv,mn,map,_,zn⟩ := strong.models
  have hEN := map.1.1.output_mem_of_pairMember imageE
  obtain_dep ⟨Z',K',β,P,Y,a,W,g,iz,ik,hβ,rankP,sy,ey,zy,_,hYN,hgN,gi,hbY,hitY,ending,_,_,_⟩ :=
    ch_target_end_l hZFC hω regular above hH model sub elem hwX smallX strong rank limit rankV limitL hκL
      rankK power imageU trace restrict hqX target skolem hDX hGX hbU hbX htb hit hEN hbE
  have badImage := bh_bad_image_l Z₀ hω rank limit strong rankK power subE bad ik imageU imageE iz
  let nn : Nonempty {x // M.mem x N} := ⟨⟨ω,strong.omega_mem⟩⟩
  let 𝒩 := rt_model_l N nn
  have native := ZFC.models_zf_l (zn.membership_l I Z₀ hω mn nn)
  let J := kp_pair_l (ZF.modelsKP native)
  let w : (𝒩).Domain := ⟨ω,strong.omega_mem⟩
  let k : (𝒩).Domain := ⟨κ',map.1.1.output_mem_of_pairMember strong.critical.image⟩
  let v : (𝒩).Domain := ⟨K',map.1.1.output_mem_of_pairMember ik⟩
  let u' : (𝒩).Domain := ⟨U',map.1.1.output_mem_of_pairMember imageU⟩
  let e' : (𝒩).Domain := ⟨E',hEN⟩
  let z : (𝒩).Domain := ⟨Z',map.1.1.output_mem_of_pairMember iz⟩
  let y : (𝒩).Domain := ⟨Y,hYN⟩
  let φ : Formula 1 6 := bh_bad_m (𝒞 := kpair_convention_l)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  let ρ : Env 𝒩 6 := ⟨Fin.cases z (Fin.cases e' (Fin.cases u' (Fin.cases v (Fin.cases k (fun _ => w))))),fun _ => z⟩
  have values : (fun j => (ρ.bound j).val) =
      Fin.cases Z' (Fin.cases E' (Fin.cases U' (Fin.cases K' (Fin.cases κ' (fun _ => ω))))) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))))))
  have read := (rr_truth_native_l I mn.1.2.1 φ (by simp -implicitDefEqProofs [φ]) ρ.bound).trans
    ((smem_formula_l I mn nn φ ρ).symm.trans (bh_bad_sat_l J native.1 ρ _ _ _ _ _ _))
  rw [values] at read
  have inside : Bh_bad_d J w k v u' e' z := read.mp badImage
  apply inside.2.2.2.2
  -- 原生目标中重新取得成员结构码；所有公式的初等性已由 ST8 证明。
  obtain_dep ⟨c',R',d',S',my,subY,elemY,_,_⟩ := rt_selem_recover_l Z₀ strong.transitive nn native
    hω strong.omega_mem u'.property hYN target sy ey
  have ey' : Bh_elem_d J w u' y := ⟨c',R',d',S',my,subY,elemY⟩
  let f : (𝒩).Domain := ⟨g,hgN⟩
  let σ : Env 𝒩 3 := ⟨Fin.cases f (Fin.cases y (fun _ => w)),fun _ => f⟩
  have small : (𝒩).CardinalLessOrEqual J y w := ⟨f,
    (Formula.satisfies_isInjectionFromTo_iff J native.1 σ .newest (.bound 1) (.bound 2)).mp
      ((rt_injection_formula_l strong.transitive nn Z₀.1 (KP.exists_pair (ZF.modelsKP Z₀))
        σ .newest (.bound 1) (.bound 2)).mpr gi)⟩
  let η : Env 𝒩 2 := ⟨Fin.cases y (fun _ => e'),fun _ => y⟩
  have cap : Ch_capture_d e' y := (ch_capture_sat_l η (.bound 1) .newest).mp
    ((rt_model_delta_l strong.transitive nn (ch_capture_delta_l (.bound 1) .newest) η).mpr
      ((ch_capture_sat_l ..).mpr ⟨b,hbE,hbY,t,htb,hitY⟩))
  have hβL := limitL.1.transitive κ hκL β hβ
  let β' : (𝒩).Domain := ⟨β,strong.cover β (ZF.v_ordinal_mem_l I Z₀ rankV hβL)⟩
  let p : (𝒩).Domain := ⟨P,strong.cover P (ZF.v_mem_l I Z₀ rankP rankV hβL)⟩
  let τ : Env 𝒩 2 := ⟨Fin.cases p (fun _ => β'),fun _ => p⟩
  have rp : V_d J β' p := (v_sigma_sat_l (ZF.modelsKP native) τ (.bound 1) .newest).mp
    ((cw_rank_absolute_l Z₀ limitL rankV strong.cover strong.transitive nn τ (.bound 1) .newest hβL).mpr rankP)
  let υ : Env 𝒩 4 := ⟨Fin.cases y (Fin.cases z (Fin.cases p (fun _ => v))),fun _ => y⟩
  have en : Ch_end_d v p z y := (ch_end_sat_l υ (.bound 3) (.bound 2) (.bound 1) .newest).mp
    ((rt_model_delta_l strong.transitive nn (ch_end_delta_l (.bound 3) (.bound 2) (.bound 1) .newest) υ).mpr
      ((ch_end_sat_l ..).mpr ending))
  exact_pack ⟨y,ey',small,(rt_member_subset_l strong.transitive nn z y).mpr zy,cap,β',p,
    strong.critical.ordinal_image.transitive κ (strong.above κ hκL) β hβ,rp,en⟩

/-- 平稳坏壳不能与像预稠密族中的任何实际低塔条件相容。
大环境、全部有限参数、限制图、Skolem 图及同时捕获的初始壳均在证明内构造。 -/
theorem bh_stationary_incompatible_l {ω δ κ L V R A₀ V₀ N S B₀ i κ' K U U' E E' A F b : M.Domain}
    (hω : M.IsOmega ω) (rank : V_d I δ V) (limit : M.IsLimitOrdinal δ)
    (strong : Wd_closed_strength_d Z₀ ω κ L V R A₀ V₀ N S B₀ i κ')
    (rankV : V_d I L V₀) (limitL : M.IsLimitOrdinal L) (hκL : M.mem κ L)
    (rankK : V_d I κ K) (power : M.IsPowerSetOf U K) (imageU : Rd_entry_d U U' i)
    (subE : M.MemberSubset E K) (imageE : Rd_entry_d E E' i)
    (bad : Bh_badset_d I ω κ K U E A) (stationary : Fs_stationary_d I ω U F A)
    (hbE : M.mem b E') (hb : Ct_cond_d I ω V b) : ¬ Ct_compatible_d I ω V A b := by
  rintro ⟨p,hp,pa,pb⟩
  obtain_dep ⟨_,_,mv,mn,map,_,_⟩ := strong.models
  have vt := v_transitive_l I rank
  have hkδ := ZF.v_ordinal_height_l Z₀ rank strong.critical.ordinal strong.critical.source
  have hKV := ZF.v_mem_l I Z₀ rankK rank hkδ
  have hUV := v_power_mem_l I rank limit hKV power
  have hAV := bad.rank_l I Z₀ limit rank hUV
  have ha : Ct_cond_d I ω V A := ⟨⟨hAV,U,F,stationary.union_l I Z₀ hω,stationary⟩,
    fun z hz => ((bad z).mp hz).2.1⟩
  obtain_dep ⟨q,restrict⟩ := ZF.exists_restriction Z₀ I i U
  obtain_dep ⟨K',_,ik⟩ := map.1.1.2.2 K hKV
  have hKU := (power K).mpr (fun _ h => h)
  have hK'U' := (map.member_l I Z₀ hω mv mn ik imageU).mp hKU
  obtain_dep ⟨e,T,mt,rt⟩ := smdl_membership_l I Z₀ ⟨K',hK'U'⟩
  have target : Smem_d I e U' T := ⟨mt,rt⟩
  obtain_dep ⟨u,C,Q,D,F₀,G,skolem⟩ := ssk_exists_l I hZFC hω e mt.2.1
  obtain_dep ⟨χ,H,B,regular,above,hH,bh,smallB,hwB,hqB,hDB,hGB,hVH⟩ := fj_environment_l hZFC hω ω q D G V
  have ht := ZF.h_transitive_l I Z₀ hH
  obtain ⟨B₁,addA⟩ := KP.exists_insert (ZF.modelsKP Z₀) B A
  obtain ⟨B₂,addb⟩ := KP.exists_insert (ZF.modelsKP Z₀) B₁ b
  have old : M.MemberSubset B B₂ := fun x hx => (addb x).mpr (Or.inl ((addA x).mpr (Or.inl hx)))
  have haB₂ := (addb A).mpr (Or.inl ((addA A).mpr (Or.inr rfl)))
  have hbB₂ := (addb b).mpr (Or.inr rfl)
  have smallB₂ := ZF.countable_insert_l I Z₀ hω (ZF.countable_insert_l I Z₀ hω smallB addA) addb
  have b₂H : M.MemberSubset B₂ H := fun x hx => ((addb x).mp hx).elim
    (fun h => ((addA x).mp h).elim (bh x) (fun eq => eq ▸ ht V hVH A hAV))
    (fun eq => eq ▸ ht V hVH b hb.1.1)
  obtain_dep ⟨c,R',mh,mr⟩ := smdl_membership_l I Z₀ ⟨ω,bh ω hwB⟩
  have model : Smem_d I c H R' := ⟨mh,mr⟩
  obtain_dep ⟨X,d,S',Z,t,sx,ex,bx,count,_,hbX,hZA,hitA,htb,hitb⟩ :=
    ch_compatible_initial_l I hZFC hω limit rank ha hb hp.1 pa pb model.1 (ht V hVH) b₂H smallB₂ haB₂ hbB₂
  have union := stationary.union_l I Z₀ hω
  have trace : Sp_inter_d U X Z := fun x => ⟨fun hx => ⟨hitA.1 x hx,(union x).mpr (hitA.2.1 x hx)⟩,
    fun hx => ((union x).mp hx.2).elim fun z hz => hitA.2.2 z hz.1 x hz.2 hx.1⟩
  have eu : M.MemberSubset E U := fun x hx => (power x).mpr (v_transitive_l I rankK x (subE x hx))
  have e'u' := (map.subset_l Z₀ hω vt strong.transitive mv mn imageE imageU).mp eu
  exact bh_target_contradiction_l hZFC hω regular above hH model sx ex (bx ω (old ω hwB)) count
    strong rank limit rankV limitL hκL rankK power imageU subE imageE trace ((bad Z).mp hZA)
    restrict (bx q (old q hqB)) target skolem (bx D (old D hDB)) (bx G (old G hGB))
    (e'u' b hbE) hbX htb hitb hbE

end YesMetaZFC.SetTheory.Stationary
