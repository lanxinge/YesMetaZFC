import YesMetaZFC.SetTheory.Pmax.Closure.NameLimitSeed

/-! # 名称下降链的实际 Ulam 调度与极限步 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 调度索引命中共同高度，原根和列举值均从给定的真实初段读取。 -/
set_predicate Cl_name_request_d / cl_name_request_m (ω C E S δ i p A) in M :=
  ⟪rd_entry0_sat_l(i,p,C) ∧ ∃ n ∈ ω, ∃ t U e, kpair0_sat_l(t,i,n) ∧
    rd_entry0_sat_l(t,U,S) ∧ δ ∈ U ∧ rd_entry0_sat_l(i,e,E) ∧ rd_entry0_sat_l(n,A,e)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 取一次准备行自己的 Ulam 表。每格保留行内平稳性，行外读取的同一实际表也逐格不交。 -/
theorem Co_prepared_q_d.name_ulam_l {ω Ω A z X p₀ u x : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (hw : M.IsOmega ω) :
    let W := smdl_structure_l I (R := Q.R) Q.src.1.2.1
    ∃ L T S : W.Domain, M.IsCartesianProduct I L.val Q.k.val ω ∧ Fn0_d L T S ∧
      (∀ y A, Rd_entry_d y A S → Id_pos_d Q.k Q.J A ∧ Oc_stationary_d Q.k A) ∧
      ∀ p q U V, Rd_entry_d p U S.val → Rd_entry_d q V S.val → p ≠ q →
        ∀ δ, M.mem δ U → ¬ M.mem δ V := by
  obtain_dep ⟨q,code⟩ := Q.code
  let P := Q.condition_l CM (p := q) code
  obtain_dep ⟨L,T,S,prod,_,fn,pos,disjoint⟩ := P.ulam_l Z hw
  let W := smdl_structure_l I (R := Q.R) Q.src.1.2.1
  let e : W.Domain → M.Domain := Subtype.val
  have inj : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I Q.src Q.transitive
  have prod' : M.IsCartesianProduct I L.val Q.k.val Q.w.val := image_product_l e inj full prod
  refine_pack ⟨L,T,S,?_,fn,pos,?_⟩
  · simpa only [Q.omega_eq] using prod'
  · intro p q U V pU qV ne δ dU dV
    obtain_dep ⟨p',U',pU',rfl,rfl⟩ := image_entry_pull_l Q.kpD Z.1 e inj full pU
    obtain_dep ⟨q',V',qV',rfl,rfl⟩ := image_entry_pull_l Q.kpD Z.1 e inj full qV
    obtain ⟨d,du,rfl⟩ := (full U' δ).mp dU
    exact disjoint p' q' U' V' pU' qV' (fun h => ne (congrArg e h)) d du
      ((image_member_l e inj full).mp dV)

set_predicate Cl_name_enum_d / cl_name_enum_m (ω D κ J P e) in M :=
  ⟪Fn0_d(ω,P,e) ∧ P ⊆ D ∧ (∀ a ∈ D, a ∈ P ↔ Id_pos_d(κ,J,a)) ∧
    (∀ a ∈ P, ∃ n ∈ ω, rd_entry0_sat_l(n,a,e))⟫

private noncomputable def cl_name_enum_body_l : Formula 1 6 :=
  cl_name_enum_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest

private theorem cl_name_enum_closed_l : cl_name_enum_body_l.FreeClosed :=
  cl_name_enum_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl

theorem cl_name_enum_delta_l {n} (ω D κ J P e : Term n) :
    (cl_name_enum_m ω D κ J P e).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (.atom ..) (.conj (.forallMem _ (.iff (.mem ..) (id_pos_delta_l ..)))
    (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))))

private noncomputable def cl_name_enum_form_l : Kh_form_m 4 :=
  .existsE (.existsE (Kh_form_m.of_formula_l cl_name_enum_body_l cl_name_enum_closed_l))

private theorem cl_name_enum_truth_l (ext : Extensional M) {P : M.Domain → Prop} (A : M.Domain)
    (tr : ∀ x, P x → ∀ y, M.mem y x → P y) (v : Fin 4 → M.Domain) (own : ∀ j, P (v j)) :
    Kh_truth_d A P cl_name_enum_form_l v ↔
      ∃ T, P T ∧ ∃ e, P e ∧ Cl_name_enum_d (v 0) (v 1) (v 2) (v 3) T e := by
  change (∃ T, P T ∧ ∃ e, P e ∧ Kh_truth_d A P (Kh_form_m.of_formula_l cl_name_enum_body_l cl_name_enum_closed_l)
    (Fin.cases e (Fin.cases T v))) ↔ _
  refine exists_congr fun T => and_congr_right fun t => exists_congr fun e => and_congr_right fun he => ?_
  let w : Fin 6 → M.Domain := Fin.cases e (Fin.cases T v)
  let ρ : Env M 6 := ⟨w,fun _ => e⟩
  exact (kh_delta0_truth_l ext A tr cl_name_enum_body_l cl_name_enum_closed_l (cl_name_enum_delta_l ..)
    w (Fin.cases he (Fin.cases t own)) he).trans
      (cl_name_enum_sat_l ext ρ (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest)

/-- 同一准备行给每个已有的内部可数条件选出真实全正集枚举，枚举图本身也有行内计数图。 -/
theorem Co_prepared_q_d.name_positive_enum_l {ω Ω A z X p₀ u x p H : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hH : H_d I Ω H)
    (P : Co_pmax_condition_d Z ω Ω z p) (pH : Kh_counted_in_d Q.D ω p) :
    ∃ e T, Kh_counted_in_d Q.D ω e ∧ Kh_counted_in_d Q.D ω T ∧
      Cl_name_enum_d ω P.D P.k.val P.J.val T e := by
  obtain_dep ⟨U,row⟩ := P.row_l Z wf hw
  obtain_dep ⟨T,sep⟩ := KP.difference_exists_d K P.J.val U
  have bounds a : M.mem a T ↔ M.mem a P.D ∧ Id_pos_d P.k.val P.J.val a :=
    (sep a).trans ⟨fun h => ⟨((row.power a).mp h.1).1,((row.power a).mp h.1).2,h.2⟩,
      fun ⟨aD,sub,pos⟩ => ⟨(row.power a).mpr ⟨aD,sub⟩,pos⟩⟩
  have sub : M.MemberSubset T P.D := fun a h => ((bounds a).mp h).1
  obtain_dep ⟨g,gi⟩ := P.count
  have count : M.CardinalLessOrEqual I T ω := co_injection_restrict_l K sub gi
  have kT := (bounds _).mpr ⟨P.k.property,fun _ h => h,row.proper_l Z⟩
  obtain_dep ⟨e,fn,onto⟩ := co_stage_enum_kp_l K count kT
  have wΩ := cl_omega_below_hartogs_l K hw hΩ
  have limΩ := co_hartogs_omega_limit_l K hw hΩ
  obtain_dep ⟨o,o0,ow⟩ := hw.1.1
  have oz := Z.1.eq_of_same_members o z fun y => iff_of_false (o0 y) (zero y)
  subst o
  have elem := Q.root_hc_l CM hw (hΩ.1.transitive ω wΩ z ow) zero
  obtain_dep ⟨q,code⟩ := Q.code
  let R := Q.condition_l CM (p := q) code
  have wk := (smem_member_l I Q.src.1 Q.src.2 Q.w Q.k).mp (cl_omega_below_hartogs_l Q.kpD Q.omega Q.height)
  have wκ : M.mem ω Q.k.val := Eq.mp (congrArg (fun t => M.mem t Q.k.val) Q.omega_eq) wk
  have ωH := co_below_height_counted_l CM R wκ
  obtain_dep ⟨V,vD,k,kD,cover⟩ := pH
  have coords := Rt_tuple_d.members_l P.code cover.1 cover.2.1
  have dH : Kh_counted_in_d Q.D ω P.D := ⟨V,vD,k,kD,cover.1,coords 0,cover.2.2⟩
  have jH : Kh_counted_in_d Q.D ω P.J.val := ⟨V,vD,k,kD,cover.1,coords 1,cover.2.2⟩
  let v : Fin 4 → M.Domain := fun j => [ω,P.D,P.k.val,P.J.val].get j
  have own : ∀ j, Kh_counted_in_d Q.D ω (v j) :=
    Fin.cases ωH (Fin.cases dH (Fin.cases (dH.transitive_l P.k.property) (Fin.cases jH (fun j => j.elim0))))
  have hc {a} (ha : Kh_counted_in_d Q.D ω a) : Hmem_d I Ω a := by
    obtain_dep ⟨T,_,f,_,cover⟩ := ha
    exact (kc_cover_hmem_l Z hΩ wΩ).mp ⟨T,f,cover⟩
  have trH := ZF.h_transitive_l I Z hH
  have tr : ∀ a, Hmem_d I Ω a → ∀ b, M.mem b a → Hmem_d I Ω b :=
    fun a ha b hb => (hH b).mp (trH a ((hH a).mpr ha) b hb)
  have tH := ZF.h_subsets_l I Z limΩ hH ((hH _).mpr (hc dH)) T sub
  have eH := kq_function_hmem_l Z hw limΩ wΩ hH ((hH _).mpr (hc ωH)) tH (fn0_function_l K fn)
  have ambient := (cl_name_enum_truth_l Z.1 A tr v (fun j => hc (own j))).mpr
    ⟨T,(hH _).mp tH,e,(hH _).mp eH,fn,sub,fun a aD => (bounds a).trans (and_iff_right aD),onto⟩
  obtain_dep ⟨T,tH,e,eH,cert⟩ :=
    (cl_name_enum_truth_l Z.1 Q.A₀ (fun _ h _ m => h.transitive_l m) v own).mp
      ((elem 4 cl_name_enum_form_l v own).mpr ambient)
  exact ⟨e,T,eH,tH,cert⟩

/-- 枚举的实际值域是该条件内全部原正集。 -/
theorem Cl_name_enum_d.range_l {ω D κ J T e : M.Domain} (h : Cl_name_enum_d ω D κ J T e) (a : M.Domain) :
    (∃ n, Rd_entry_d n a e) ↔ M.mem a D ∧ Id_pos_d κ J a := by
  obtain_dep ⟨fn,sub,read,onto⟩ := h
  refine ⟨fun ⟨n,na⟩ => ?_,fun ⟨aD,pos⟩ => ?_⟩
  · have aT := (fn.bound_l na).2
    exact ⟨sub a aT,(read a (sub a aT)).mp aT⟩
  · obtain_dep ⟨n,_,na⟩ := onto a ((read a aD).mpr pos)
    exact ⟨n,na⟩

/-- 一次极限步使用既定的 Ulam 表。到期时兑现唯一旧正集，无任务时使用旧根的整个临界序数。 -/
theorem Co_prepared_q_d.name_scheduled_limit_l
    {ω Ω Λ m B₀ K₀ z A H t f g B R X p₀ u x β C E S : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀)
    (sub : M.MemberSubset A B₀) (hH : H_d I Ω H) (zw : M.mem z ω) (tw : M.mem t ω)
    (index : Kc_index_d I ω f g) (ord : Co_pmax_poset_d Z ω Ω z B R)
    (codes : ∀ r s, Rd_entry_d r s R ↔ ∃ b, M.mem b A ∧ Co_name_label_d H ω z f g b r s t)
    (limβ : M.IsLimitOrdinal β) (βκ : M.mem β Q.k.val)
    (cH : Kh_counted_in_d Q.D ω C) (cf : M.IsSetFunction I C) (cd : M.IsDomainOf I β C)
    (desc : ∀ {i j p q}, M.mem i j → Rd_entry_d i p C → Rd_entry_d j q C →
      p ≠ q ∧ Rd_entry_d q p R)
    (ef : M.IsSetFunction I E)
    (enums : ∀ {i p e}, Rd_entry_d i p C → Rd_entry_d i e E →
      M.IsSetFunction I e ∧ ∀ (P : Co_pmax_condition_d Z ω Ω z p) n a, M.mem n ω → Rd_entry_d n a e →
        M.mem a P.D ∧ Id_pos_d P.k.val P.J.val a)
    (disjoint : ∀ p q U V, Rd_entry_d p U S → Rd_entry_d q V S → p ≠ q →
      ∀ δ, M.mem δ U → ¬ M.mem δ V) :
    ∃ δ q, ∃ U : Co_pmax_condition_d Z ω Ω z q, Kh_counted_in_d Q.D ω q ∧
      M.IsLimitOrdinal δ ∧ M.mem δ Q.k.val ∧ M.mem β U.k.val ∧
      (∀ x, M.mem x δ ↔ ∃ i p, Rd_entry_d i p C ∧ ∃ P : Co_pmax_condition_d Z ω Ω z p, M.mem x P.k.val) ∧
      (∀ i p, Rd_entry_d i p C → ∀ P : Co_pmax_condition_d Z ω Ω z p,
        Co_pmax_lt_d Z P U ∧ Cl_saved_archive_d U.D ω z U.k.val U.a.val U.J.val p) ∧
      ∀ i p a, Cl_name_request_d ω C E S δ i p a →
        ∃ w : Fin 19 → M.Domain, (∀ j, M.mem (w j) U.D) ∧ Cl_limit_record_d ω z U.k.val U.a.val p w ∧
          w 18 = U.J.val ∧ ∃ a', Rd_entry_d a a' (w 14) ∧ M.mem δ a' := by
  classical
  have qualify i p (ip : Rd_entry_d i p C) : Nonempty (Co_pmax_condition_d Z ω Ω z p) := by
    obtain_dep ⟨j,jβ,ij⟩ := limβ.2.2 i ((cd i).mpr ⟨p,ip⟩)
    obtain_dep ⟨r,jr⟩ := (cd j).mp jβ
    exact (ord.carrier p).mp ((ord.relation.2 _ _ (desc ij ip jr).2).2)
  have zβ := limβ.1.empty_mem_of_nonempty K limβ.2.1 zero
  obtain_dep ⟨p,zp⟩ := (cd z).mp zβ
  obtain_dep ⟨_,δ,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,height,_,_⟩ :=
    Q.name_prefix_rows_l CM wf hw zero hΩ hH ord limβ βκ zp cH cf cd desc
  have unique {i j p r b a} (h : Cl_name_request_d ω C E S δ i p b)
      (h' : Cl_name_request_d ω C E S δ j r a) : i = j ∧ p = r ∧ b = a := by
    obtain_dep ⟨ip,n,_,k,V,e,tag,kV,dV,ie,nb⟩ := h
    obtain_dep ⟨jr,m,_,l,W,g,tag',lW,dW,jg,ma⟩ := h'
    have eq := Classical.byContradiction (fun ne : k ≠ l => disjoint k l V W kV lW ne δ dV dW)
    subst l
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    have pr := cf.2 i p r ip jr
    have eg := ef.2 i e g ie jg
    exact ⟨rfl,pr,(enums ip ie).1.2 n b a nb (eg.symm ▸ ma)⟩
  obtain_dep ⟨i,r,a,P,ir,aD,positive,selected⟩ :
      ∃ i r a, ∃ P : Co_pmax_condition_d Z ω Ω z r, Rd_entry_d i r C ∧ M.mem a P.D ∧
        Id_pos_d P.k.val P.J.val a ∧
        ∀ j s b, Cl_name_request_d ω C E S δ j s b → r = s ∧ a = b := by
    by_cases due : ∃ i r a, Cl_name_request_d ω C E S δ i r a
    · obtain_dep ⟨i,r,a,req⟩ := due
      have data := req
      obtain_dep ⟨ir,n,nw,k,V,e,tag,kV,dV,ie,na⟩ := data
      obtain ⟨P⟩ := qualify i r ir
      obtain_dep ⟨aD,pos⟩ := (enums ir ie).2 P n a nw na
      exact_pack ⟨i,r,a,P,ir,aD,pos,fun _ _ _ req' => (unique req req').2⟩
    · obtain ⟨P⟩ := qualify z p zp
      obtain_dep ⟨_,row⟩ := P.row_l Z wf hw
      exact_pack ⟨z,p,P.k.val,P,zp,P.k.property,⟨fun _ h => h,row.proper_l Z⟩,
        fun j s b req => (due ⟨j,s,b,req⟩).elim⟩
  obtain_dep ⟨γ,q,U,qH,lim,γκ,high,read,lower,hit⟩ :=
    Q.name_prefix_step_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc sub hH zw tw index ord codes
      limβ βκ cH cf cd desc ir P aD positive
  have eq := Z.1.eq_of_same_members γ δ fun x => (read x).trans (height x).symm
  subst γ
  refine_pack ⟨δ,q,U,qH,lim,γκ,high,read,lower,fun j s b req => ?_⟩
  obtain ⟨rfl,rfl⟩ := selected j s b req
  exact hit

end YesMetaZFC.SetTheory.Pmax
