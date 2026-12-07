import YesMetaZFC.SetTheory.Pmax.Closure.ForcingOrderLR

/-! # 任意旧可数序数以上的实际 Pmax 稠密集 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 将一个指定的遗传可数对象及内部计数证书共同送入实际加强。 -/
theorem co_prepared_counted_in_l {ω Ω Λ m B₀ K₀ z p x : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ t, ¬ M.mem t z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀)
    (P : Co_pmax_condition_d Z ω Ω z p) (small : Hmem_d I Ω x) :
    ∃ q, ∃ Q : Co_pmax_condition_d Z ω Ω z q, Kh_counted_in_d Q.D ω x ∧ Co_pmax_lt_d Z P Q := by
  have wΩ := cl_omega_below_hartogs_l K hw hΩ
  obtain_dep ⟨T,h,cover⟩ := (kc_cover_hmem_l Z hΩ wΩ).mpr small
  obtain_dep ⟨o,oz,ow⟩ := hw.1.1
  have zw : M.mem z ω := Z.1.eq_of_same_members o z (fun t => iff_of_false (oz t) (zero t)) ▸ ow
  obtain_dep ⟨f,g,index⟩ := kc_index_exists_l Z hw
  obtain_dep ⟨b,D,F,bin,iso⟩ := kc_object_encode_l Z hw zw index cover
  obtain_dep ⟨q,Q,bQ,pq⟩ := co_prepared_contains_binary_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc P bin
  have wD : M.mem ω Q.D := Eq.mp (congrArg (fun t => M.mem t Q.D) Q.omega_eq) Q.w.property
  have sep : Sep_schema_d (smdl_structure_l I (R := Q.R) Q.src.1.2.1) :=
    Co_zf_core_d.separates_l Q.circle.core
  have nw : (smdl_structure_l I (R := Q.R) Q.src.1.2.1).IsOmega ⟨ω,wD⟩ := by
    have eq : Q.w = ⟨ω,wD⟩ := Subtype.ext Q.omega_eq
    exact eq ▸ Q.omega
  obtain_dep ⟨L,lD,prod,fD,gD⟩ := index.owned_l Z Q.src Q.transitive Q.kpD sep hw wD nw
  obtain_dep ⟨U,G,dD,uD,gD',xD,decoded⟩ :=
    iso.decode_owned_l Z wf Q.src Q.transitive Q.kpD sep zw wD lD fD gD bQ prod index.fst index.snd
  obtain_dep ⟨H,hD,good⟩ := kc_iso_cover_in_l Z Q.transitive Q.src Q.kpD wD
    (Q.transitive ω wD z zw) fD gD bQ dD uD gD' xD decoded
  exact ⟨q,Q,⟨U,uD,H,hD,good⟩,pq⟩

/-- 收回的计数图属于目标条件，故该条件自身判定指定序数小于它的 ω₁。 -/
theorem co_counted_below_height_l {ω Ω z q α : M.Domain}
    (Q : Co_pmax_condition_d Z ω Ω z q) (oa : M.IsOrdinal α) (count : Kh_counted_in_d Q.D ω α) :
    M.mem α Q.k.val := by
  obtain_dep ⟨A,aD,h,hD,cov⟩ := count
  have αD := Q.transitive A aD α cov.2.1
  let E := smdl_structure_l I (R := Q.R) Q.src.1.2.1
  let a : E.Domain := ⟨α,αD⟩
  let b : E.Domain := ⟨A,aD⟩
  have wD : M.mem ω Q.D := Eq.mp (congrArg (fun t => M.mem t Q.D) Q.omega_eq) Q.w.property
  have mem (x y : E.Domain) := smem_member_l I Q.src.1 Q.src.2 x y
  have sub : E.MemberSubset a b := fun x hx => (mem x b).mpr (cov.1 α cov.2.1 x.val ((mem x a).mp hx))
  have inj : M.IsSetInjectionFromTo I h A ω := ⟨fn0_function_l K cov.2.2.1,fun x y i xi yi =>
    cov.2.2.2 x (cov.2.2.1.bound_l xi).1 y (cov.2.2.1.bound_l yi).1 i (cov.2.2.1.bound_l xi).2 xi yi⟩
  have inj' := (co_injection_inside_l Z Q.src Q.transitive Q.kpD aD wD hD).mpr inj
  have atW : E.IsSetInjectionFromTo (kp_pair_l Q.kpD) ⟨h,hD⟩ b Q.w := by
    have eq : Q.w = ⟨ω,wD⟩ := Subtype.ext Q.omega_eq
    exact eq.symm ▸ inj'
  have ord := (cl_inside_ordinal_l Z Q.src Q.transitive Q.kpD a).mpr oa
  exact (mem a Q.k).mp ((Q.height.2 a ord).mpr (co_injection_restrict_l Q.kpD sub atW))

/-- 行内高度以下的每个序数都有行内可数传递覆盖。使用其上的一个内部可数序数作覆盖。 -/
theorem co_below_height_counted_l {ω Ω z q α : M.Domain}
    (Q : Co_pmax_condition_d Z ω Ω z q) (aκ : M.mem α Q.k.val) : Kh_counted_in_d Q.D ω α := by
  let L := smdl_structure_l I (R := Q.R) Q.src.1.2.1
  let a : L.Domain := ⟨α,Q.transitive _ Q.k.property _ aκ⟩
  have mem (x y : L.Domain) := smem_member_l I Q.src.1 Q.src.2 x y
  obtain_dep ⟨b,bk,ab⟩ := (co_hartogs_omega_limit_l Q.kpD Q.omega Q.height).2.2 a ((mem a Q.k).mpr aκ)
  have ob := Q.height.1.mem bk
  obtain_dep ⟨f,inj⟩ := (Q.height.2 b ob).mp bk
  have ext := (co_injection_inside_l Z Q.src Q.transitive Q.kpD b.property Q.w.property f.property).mp inj
  rw [Q.omega_eq] at ext
  have tr := ((cl_inside_ordinal_l Z Q.src Q.transitive Q.kpD b).mp ob).transitive
  exact_pack ⟨b.val,b.property,f.val,f.property,tr,(mem a b).mp ab,fn0_of_function_l K ext.1,
    fun s _ t _ i _ si ti => ext.2 s t i si ti⟩

/-- 母背景中的任意条件都有精确高于指定可数序数的实际严格加强。 -/
theorem co_prepared_height_l {ω Ω Λ m B₀ K₀ z p α : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ t, ¬ M.mem t z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀)
    (P : Co_pmax_condition_d Z ω Ω z p) (aΩ : M.mem α Ω) :
    ∃ q, ∃ Q : Co_pmax_condition_d Z ω Ω z q, M.mem α Q.k.val ∧ Co_pmax_lt_d Z P Q := by
  obtain_dep ⟨f,id⟩ := ZF.exists_identityBijection Z I ω
  have reg := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,f,id.1⟩ hΩ
  obtain_dep ⟨H,hH⟩ := ZF.h_exists_l I Z reg.isCardinal
  have small := (hH α).mp (ZF.h_ordinal_l I Z reg.isLimitOrdinal hH aΩ)
  obtain_dep ⟨q,Q,count,pq⟩ := co_prepared_counted_in_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc P small
  exact ⟨q,Q,co_counted_below_height_l CM Q (hΩ.1.mem aΩ) count,pq⟩

variable (k : M.Models KP) in
private set_predicate Co_above_height_d / co_above_height_m (ω α p) in M using k, k.1 :=
  ⟪∃ D U a κ, rt_tuple_sat_l(consₛ(D,consₛ(U,constₛ(1,a))),p) ∧ Cl_upper_height_d(D,ω,κ) ∧ α ∈ κ⟫

private theorem co_above_height_iff_l (W : M.Models ZF) {ω Ω z p α : M.Domain} (Q : Co_pmax_condition_d W ω Ω z p) :
    Co_above_height_d ω α p ↔ M.mem α Q.k.val := by
  constructor
  · rintro ⟨D,U,a,κ,code,height,ha⟩
    have d : D = Q.D := congrFun (rt_tuple_inj_l code Q.code) 0
    have eq := cl_upper_height_unique_l W (d ▸ height) (cl_condition_height_l W Q)
    exact eq ▸ ha
  · intro ha
    exact_pack ⟨Q.D,Q.J.val,Q.a.val,Q.k.val,Q.code,cl_condition_height_l W Q,ha⟩

/-- 对每个旧 α<ω₁，从实际 L(ℝ) 偏序中分离出高条件的稠密集。
    任意原泛型在每个已有条件以下都命中这一高度要求。 -/
theorem co_pmax_dense_height_lr_l {ω Ω Λ m B₀ K₀ z : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀) :
    let W := InnerModel.Relative.lr_model_zf_l Z
    let N := InnerModel.Relative.lr_model_l Z
    ∃ w k z₀ B R : N.Domain, w.val = ω ∧ k.val = Ω ∧ z₀.val = z ∧ Co_pmax_poset_d W w k z₀ B R ∧
      Co_pmax_poset_d Z ω Ω z B.val R.val ∧
      ∀ α, N.mem α k → ∃ D, (∀ p, N.mem p D ↔
        ∃ P : Co_pmax_condition_d W w k z₀ p, N.mem α P.k.val) ∧
        (∀ p, N.mem p B → Dense_d N B R B (fun q => N.mem q D) p) ∧
        ∀ G, Generic_d N B R B G → ∀ p, G p →
          ∃ q, G q ∧ Entry_d N q p R ∧ N.mem q D := by
  dsimp only
  let W := InnerModel.Relative.lr_model_zf_l Z
  let N := InnerModel.Relative.lr_model_l Z
  let L := ZF.modelsKP W
  obtain_dep ⟨w,k,z₀,B,R,ew,ek,ez,ow,_,inner,outer⟩ := co_pmax_lr_l CM wf hw zero hΩ
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := lr_inclusion_full_l Z
  have mem {x y : N.Domain} : M.mem (e x) (e y) ↔ N.mem x y := image_member_l e ei full
  have entry := image_entry_iff_l e ei full (KP.exists_pair L) Z.1
  have ew' : e w = ω := ew
  have ek' : e k = Ω := ek
  have ez' : e z₀ = z := ez
  have hw' : M.IsOmega (e w) := ew'.symm ▸ hw
  have hΩ' : M.IsHartogsNumber I (e k) (e w) := ew'.symm ▸ ek'.symm ▸ hΩ
  have zero₀ a (ha : N.mem a z₀) := zero (e a) (ez' ▸ mem.mpr ha)
  have zero' a (ha : M.mem a (e z₀)) := zero a (ez' ▸ ha)
  have wΛ' : M.mem (e w) Λ := ew'.symm ▸ wΛ
  have baire' : Baire_d I (e w) B₀ := ew'.symm ▸ baire
  obtain_dep ⟨_,_,_,_,_,_,hc⟩ := lr_hc_agreement_l Z hw hΩ
  have cover x (hx : Hmem_d I (e k) x) : ∃ a, e a = x :=
    ((hc x).mp (ek' ▸ hx)).imp fun _ h => h.1
  have outer' : Co_pmax_poset_d Z (e w) (e k) (e z₀) (e B) (e R) := by rw [ew',ek',ez']; exact outer
  have qualify p := co_condition_absolute_l W e ei full CM (p := p) wf ow hw' hΩ' cover zero₀
  refine_pack ⟨w,k,z₀,B,R,ew,ek,ez,inner,outer,?_⟩
  intro α hα
  have aΩ : M.mem (e α) (e k) := mem.mpr hα
  let ρ : Env N 2 := ⟨fun i => [w,α].get i,fun _ => α⟩
  let φ : UnarySchema 2 := {code := closedₛ co_above_height_m (.bound 1) (.bound 2) .newest}
  obtain_dep ⟨D,hD⟩ := ZF.separation_exists_d W φ ρ B
  have read p : N.mem p D ↔ N.mem p B ∧ Co_above_height_d w α p :=
    (hD p).trans (and_congr_right fun _ => readₛ co_above_height_sat_l L (ρ.push p) ..)
  have highCode p : N.mem p D ↔ ∃ Q : Co_pmax_condition_d W w k z₀ p, N.mem α Q.k.val := by
    constructor
    · intro dp
      obtain_dep ⟨pb,high⟩ := (read p).mp dp
      obtain ⟨Q⟩ := (inner.carrier p).mp pb
      exact ⟨Q,(co_above_height_iff_l W Q).mp high⟩
    · rintro ⟨Q,high⟩
      exact (read p).mpr ⟨(inner.carrier p).mpr ⟨Q⟩,(co_above_height_iff_l W Q).mpr high⟩
  have extend p (pB : N.mem p B) : ∃ q, Below_d N B R B q p ∧ N.mem q D := by
    obtain ⟨P⟩ := (inner.carrier p).mp pB
    obtain ⟨A⟩ := (qualify p).mp ⟨P⟩
    obtain_dep ⟨q,Q,high,pq⟩ := co_prepared_height_l CM wf hw' zero' hΩ' hΛ wΛ' cof Λm meas baire' tc A aΩ
    have qb : M.mem q (e B) := (outer'.carrier q).mpr ⟨Q⟩
    obtain ⟨q₀,qB,rfl⟩ := (full B q).mp qb
    obtain ⟨C⟩ := (qualify q₀).mpr ⟨Q⟩
    have hit : Entry_d N q₀ p R := (entry q₀ p R).mpr ((outer'.edges (e p) (e q₀) A Q).mpr (.inr pq))
    obtain_dep ⟨_,_,_,height,_,_⟩ := co_condition_coords_image_l W CM e ei full C Q
    exact ⟨q₀,⟨qB,fun eq => KP.mem_irrefl_d L B (eq ▸ qB),hit⟩,
      (highCode q₀).mpr ⟨C,mem.mp (height.symm ▸ high)⟩⟩
  refine ⟨D,highCode,fun p _ q qp => extend q qp.1,?_⟩
  intro G generic p hp
  let η : Env N 3 := ⟨fun i => [R,p,D].get i,fun _ => p⟩
  let ψ : UnarySchema 3 := {code := closedₛ .conj (rd_entry0_m .newest (.bound 2) (.bound 1)) (.mem .newest (.bound 3))}
  have desc q : ψ.denote η q ↔ Entry_d N q p R ∧ N.mem q D := by
    apply (UnarySchema.read_open _ _ η q).trans
    apply (Formula.satisfies_conj_iff ..).trans
    exact and_congr (rd_entry0_sat_l W.1 (η.push q) ..) Iff.rfl
  exact generic_pick_l W generic ⟨3,ψ,η,desc⟩ hp (fun q qp => by
    obtain_dep ⟨r,rq,rd⟩ := extend q qp.1
    exact ⟨r,rq,inner.order.trans r q p rq.1 qp.1 (generic.proper p hp).1 rq.2.2 qp.2.2,rd⟩)

end YesMetaZFC.SetTheory.Pmax
