import YesMetaZFC.SetTheory.Pmax.Closure.GenericHereditaryDecode

/-! # 第一不可数幂集生成的相对构造模型读回小档案和 NS -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Relative Ideal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem cl_la_member_full_l {S : M.Domain} (tr : M.TransitiveSet S)
    (a : (la_model_l S (ZF.models_kpi_l Z)).Domain) (x : M.Domain) :
    M.mem x a.val ↔ ∃ b, (la_model_l S (ZF.models_kpi_l Z)).mem b a ∧ b.val = x :=
  ⟨fun h => ⟨⟨x,la_transitive_l S (ZF.models_kpi_l Z) tr a.property h⟩,h,rfl⟩,
    fun ⟨_,h,eq⟩ => eq ▸ h⟩

include Z in
theorem cl_la_nested_l {S T x : M.Domain} (tr : M.TransitiveSet S) (tL : La_d S T) (xL : La_d T x) :
    La_d S x := by
  let K₀ := ZF.models_kpi_l Z
  let N := la_model_l S K₀
  have native : N.Models KPi := ZF.models_kpi_l (la_model_zf_l S Z tr)
  have ei : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ h => Subtype.ext h
  have full := cl_la_member_full_l Z tr
  obtain_dep ⟨α,Y,layer,xy⟩ := xL
  let a : N.Domain := ⟨α,la_ordinal_l S K₀ tr layer.1⟩
  let t : N.Domain := ⟨T,tL⟩
  obtain_dep ⟨V,val⟩ := ja_value_exists_l (M := N) t native a
  have outer := ja_value_image_l (M := N) (N := M) Subtype.val ei full val
  have eq : V.val = Y := ja_value_unique_l T K₀ outer layer.2
  have vL : La_d S Y := eq ▸ V.property
  exact la_transitive_l S K₀ tr vL xy

/-- 用所有 Ω 子集的实际坍塌值收集整个 H(Ω⁺)，在同一底层上读取实际 NS。 -/
theorem cl_lpowerset_archive_l {ω Ω μ P S H NS : M.Domain}
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (hμ : M.IsHartogsNumber I μ Ω)
    (pow : M.IsPowerSetOf P Ω) (seed : Tc_d P S) (layer : H_d I μ H) (ns : Ns_ideal_d Ω NS) :
    La_d S H ∧ La_d S NS := by
  let K₀ := ZF.models_kpi_l Z
  let N := la_model_l S K₀
  let W := la_model_zf_l S Z seed.1
  let k := ZF.modelsKP W
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := cl_la_member_full_l Z seed.1
  let p : N.Domain := ⟨P,la_transitive_l S K₀ seed.1 (la_seed_l S K₀) seed.2.1⟩
  let Ω₀ : N.Domain := ⟨Ω,la_ordinal_l S K₀ seed.1 hΩ.1⟩
  obtain_dep ⟨z,zero⟩ := KP.exists_empty K
  let z₀ : N.Domain := ⟨z,la_ordinal_l S K₀ seed.1 (Structure.IsOrdinal.of_no_members zero)⟩
  let σ : Env N 1 := ⟨fun _ => Ω₀,fun _ => Ω₀⟩
  have ord : N.IsOrdinal Ω₀ := (KP.ord0_sat_l k σ .newest).mp
    ((delta0_image_l e ei full (KP.ord0_delta_l _) σ).mpr
      ((KP.ord0_sat_l K (image_env_l e σ) .newest).mpr hΩ.1))
  let ρ : Env N 2 := ⟨Fin.cases Ω₀ (fun _ => z₀),fun _ => z₀⟩
  let φ : BinarySchema 2 := {code := closedₛ cl_hvalue_m (.bound 2) (.bound 3) (.bound 1) .newest}
  have spec b x : φ.denote ρ b x ↔ Cl_hvalue_d Ω₀ z₀ b x := readₛ cl_hvalue_sat_l k ((ρ.push b).push x) ..
  let ψ : UnarySchema 2 := {code := .existsE φ.code}
  obtain_dep ⟨D,sep⟩ := ZF.separation_exists_d W ψ ρ p
  have rd b : N.mem b D ↔ N.mem b p ∧ ∃ x, Cl_hvalue_d Ω₀ z₀ b x :=
    (sep b).trans (and_congr_right fun _ => exists_congr (spec b))
  obtain ⟨H₀,rh⟩ := ZF.exists_functionalImageOn W φ ρ D
    (fun b hb => ((rd b).mp hb).2.imp fun x hx => (spec b x).mpr hx)
    (fun b _ x y hx hy => cl_hvalue_unique_l W ((spec b x).mp hx) ((spec b y).mp hy))
  obtain ⟨ι,idΩ⟩ := ZF.exists_identityBijection Z I Ω
  have Ωμ := (hμ.2 Ω hΩ.1).mpr ⟨ι,idΩ.1⟩
  have hEq : e H₀ = H := Z.1.eq_of_same_members _ _ fun x => by
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := (full H₀ x).mp hx
      obtain_dep ⟨b,bd,ba⟩ := (rh a).mp ha
      obtain_dep ⟨L,ν,F,E,R,r,V,f,_,code,iso,ra⟩ :=
        cl_hvalue_image_l Z k e ei full ((spec b a).mp ba)
      obtain_dep ⟨g,gg⟩ := ZF.exists_inverseBijection Z I (iso.bijection_l K)
      obtain_dep ⟨h,hh⟩ := ZF.exists_inclusionInjection Z I code.1
      exact (layer _).mpr (ZF.hmem_of_transitive_l I Z iso.transitive (iso.function.bound_l ra).2 Ωμ
        (ZF.exists_compositionInjection Z I gg.1 hh))
    · intro hx
      obtain_dep ⟨V,ν,tc,νμ,⟨a,aa⟩⟩ := (layer x).mp hx
      obtain_dep ⟨b,bb⟩ := (hμ.2 ν (hμ.1.mem νμ)).mp νμ
      obtain_dep ⟨B,L,η,F,D,R,r,Y,g,bΩ,sq,read,iso,rx,tx⟩ := cl_hsmall_encode_l Z hw hΩ zero
        ⟨V,tc,ZF.exists_compositionInjection Z I aa bb⟩
      obtain ⟨b,bp,rfl⟩ := (full p B).mp ((pow B).mpr bΩ)
      obtain_dep ⟨y,ey,hy,_⟩ := cl_hsmall_decode_l Z k e ei full (ZF.separates_l W) (z := z₀) (B := b) ord sq read iso rx tx
      exact (full H₀ x).mpr ⟨y,(rh y).mpr ⟨b,(rd b).mpr ⟨bp,y,hy⟩,(spec b y).mpr hy⟩,ey⟩
  refine ⟨hEq ▸ H₀.property,?_⟩
  let ξ : Env N 2 := ⟨Fin.cases p (fun _ => Ω₀),fun _ => Ω₀⟩
  let χ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (.conj (oc_club_m (.bound 3) .newest)
      (Formula.forallMem (.bound 1) (.neg (.mem .newest (.bound 1)))))
    delta0 := deltaₛ .existsMem _ (.conj (oc_club_delta_l ..) (.forallMem _ (.neg (.mem ..)))) }
  have actual {b : N.Domain} (bp : N.mem b p) : χ.toUnarySchema.denote ξ b ↔ M.mem (e b) NS := by
    have h := delta0_image_l e ei full χ.delta0 (ξ.push b)
    have BΩ : M.MemberSubset (e b) Ω := (pow _).mp ((full p _).mpr ⟨b,bp,rfl⟩)
    apply (UnarySchema.denote_iff χ.toUnarySchema ξ b).trans
    refine h.trans ?_
    change Formula.satisfies (image_env_l e (ξ.push b)) χ.code.erase ↔ _
    simp only [schema_read, χ,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,oc_club_sat_l,
      Formula.satisfies_forallMem_iff,Formula.satisfies_neg_iff,Formula.satisfies_mem_iff]
    change (∃ T, M.mem T P ∧ Oc_club_d Ω T ∧ ∀ x, M.mem x (e b) → ¬ M.mem x T) ↔ _
    constructor
    · rintro ⟨T,_,cl,dis⟩
      exact (ns (e b)).mpr ⟨BΩ,T,cl,dis⟩
    · intro h
      obtain_dep ⟨_,T,cl,dis⟩ := (ns (e b)).mp h
      exact ⟨T,(pow T).mpr cl.1.1,cl,dis⟩
  obtain ⟨NS₀,rn⟩ := KP.separation_exists_d k χ ξ p
  have ne : e NS₀ = NS := Z.1.eq_of_same_members _ _ fun x => by
    constructor
    · intro hx
      obtain ⟨b,bn,rfl⟩ := (full NS₀ x).mp hx
      obtain_dep ⟨bp,h⟩ := (rn b).mp bn
      exact (actual bp).mp h
    · intro hx
      obtain ⟨b,bp,rfl⟩ := (full p x).mp ((pow x).mpr ((ns x).mp hx).1)
      exact (full NS₀ _).mpr ⟨b,(rn b).mpr ⟨bp,(actual bp).mpr hx⟩,rfl⟩
  exact ne ▸ NS₀.property

/-- 相对构造模型中的 Baire 空间与整个扩张相同，种子由两次并的实际方程固定。 -/
theorem cl_lpowerset_real_seed_l {ω Ω μ P S H B T : M.Domain}
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (hμ : M.IsHartogsNumber I μ Ω)
    (seed : Tc_d P S) (layer : H_d I μ H) (hL : La_d S H) (baire : Baire_d I ω B) (tc : Tc_d B T) :
    La_d S T := by
  let K₀ := ZF.models_kpi_l Z
  let N := la_model_l S K₀
  let W := la_model_zf_l S Z seed.1
  let k := ZF.modelsKP W
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := cl_la_member_full_l Z seed.1
  let w : N.Domain := ⟨ω,la_ordinal_l S K₀ seed.1 (hw.isOrdinal K)⟩
  have ow : N.IsOmega w := la_omega_l S Z seed.1 hw
  obtain_dep ⟨b,bb⟩ := baire_exists_l (kp_pair_l k) W ow
  have real (a : N.Domain) : Fn0_d w w a ↔ Fn0_d ω ω (e a) := by
    let ρ : Env N 2 := ⟨Fin.cases w (fun _ => a),fun _ => w⟩
    exact (fn0_sat_l k.1 ρ (.bound 0) (.bound 0) (.bound 1)).symm.trans
      ((delta0_image_l e ei full (fn0_delta_l ..) ρ).trans (fn0_sat_l Z.1 (image_env_l e ρ) ..))
  obtain ⟨i,idω⟩ := ZF.exists_identityBijection Z I ω
  obtain ⟨g,idΩ⟩ := ZF.exists_identityBijection Z I Ω
  have wΩ := (hΩ.2 ω (hw.isOrdinal K)).mpr ⟨i,idω.1⟩
  have Ωμ := (hμ.2 Ω hΩ.1).mpr ⟨g,idΩ.1⟩
  have wμ := hμ.1.transitive Ω Ωμ ω wΩ
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw)
    ⟨hμ.isCardinal Z I,ZF.exists_inclusionInjection Z I (hμ.1.transitive ω wμ)⟩
  have wH := ZF.h_ordinal_l I Z lim layer wμ
  obtain_dep ⟨L,prod⟩ := ZF.exists_cartesianProduct Z I ω ω
  have lH := ZF.h_product_limit_l Z hw lim wμ layer wH wH prod
  have same : e b = B := Z.1.eq_of_same_members _ _ fun x => by
    constructor
    · intro hx
      obtain ⟨a,ab,rfl⟩ := (full b x).mp hx
      exact (baire.2 (e a)).mpr (fn0_function_l K ((real a).mp (fn0_of_function_l k ((bb.2 a).mp ab))))
    · intro hx
      have fn := fn0_of_function_l K ((baire.2 x).mp hx)
      have xH := ZF.h_subsets_l I Z lim layer lH x (fun p hp => (prod p).mpr (fn.1 p hp))
      let a : N.Domain := ⟨x,la_transitive_l S K₀ seed.1 hL xH⟩
      exact (full b x).mpr ⟨a,(bb.2 a).mpr (fn0_function_l k ((real a).mpr fn)),rfl⟩
  obtain_dep ⟨s,ts⟩ := ZF.tc_exists_l (kp_pair_l k) W b
  obtain_dep ⟨j,idw⟩ := ZF.exists_identityBijection W (kp_pair_l k) w
  have nonempty : ∃ r, N.mem r b := ⟨j,(bb.2 j).mpr idw.1.1⟩
  have shape := (rf_seed0_iff_l k (ow.transitive k) (fun x hx => fn0_of_function_l k ((bb.2 x).mp hx)) nonempty).mpr ts
  let ρ : Env N 3 := ⟨fun i => [w,b,s].get i,fun _ => b⟩
  have shaped : Rf_seed0_d ω (e b) (e s) :=
    (rf_seed0_sat_l Z.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)).mp
      ((delta0_image_l e ei full (rf_seed0_delta_l ..) ρ).mp ((rf_seed0_sat_l W.1 ρ ..).mpr shape))
  have ne : ∃ r, M.mem r B := ⟨i,(baire.2 i).mpr idω.1.1⟩
  have ts' := (rf_seed0_iff_l K (hw.transitive K) (fun x hx => fn0_of_function_l K ((baire.2 x).mp hx)) ne).mp (same ▸ shaped)
  exact (tc_unique_l Z.1 ts' tc) ▸ s.property

end YesMetaZFC.SetTheory.Pmax
