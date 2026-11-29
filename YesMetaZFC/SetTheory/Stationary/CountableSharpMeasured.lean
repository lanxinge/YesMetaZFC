import YesMetaZFC.Model.Forcing.Ground.SmallMeasureRows
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Cardinal
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureNormalization
import YesMetaZFC.SetTheory.Stationary.CountableSharp
import YesMetaZFC.Model.Forcing.Collapse.ProductQueryTop
import YesMetaZFC.SetTheory.InnerModel.ProofCode.Syntax
import YesMetaZFC.Model.SetTheory.EM.BlueprintLongQuotient
import YesMetaZFC.SetTheory.Card.PowerBound
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.InnerModel.Relative.RealCapture
import YesMetaZFC.Model.SetTheory.EM.BlueprintPacked

/-! # 对称实数并的测度源与实际短层 sharp -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Relative Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l zC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))

/-- 外部可达的内部 ω 的每个元素都有有限后继码。 -/
theorem cr_omega_standard_l (z : M.Models ZF) {ω : M.Domain} (hw : M.IsOmega ω)
    (acc : Acc M.mem ω) : ∀ x, M.mem x ω → ∃ n, Num_d n x := by
  have num {x : M.Domain} (a : Acc M.mem x) : M.mem x ω → ∃ n, Num_d n x := by
    induction a with
    | intro x _ ih =>
      intro h
      by_cases ne : ∃ y, M.mem y x
      · obtain ⟨y,hy,s⟩ := hw.exists_predecessor_of_mem_of_nonempty z h ne
        obtain ⟨n,hn⟩ := ih y s.predecessor_mem hy
        exact ⟨n+1,y,hn,s⟩
      · exact ⟨0,fun y hy => ne ⟨y,hy⟩⟩
  exact fun x hx => num (acc.inv hx) hx

/-- 同一完整标准语言的原蓝图项，在每个实际序数长度上严格降低实际序数秩。 -/
def Cr_long_d (ω B : M.Domain) (P : M.Domain → Prop) : Prop :=
  ∃ C T, Scode_d I ω C ∧ M.IsCartesianProduct I T C ω ∧
    ∀ α, M.IsOrdinal α → Bl_types_d Z ω B α T P ∧
      ∃ β, M.IsOrdinal β ∧ ∃ r : Bp_term_m I ω B α T → {x // M.mem x β},
        ∀ s t, Bp_atom_on_d I ω B α T P true s t → M.mem (r s).val (r t).val

theorem Cr_long_d.congr_l {ω B : M.Domain} {P Q : M.Domain → Prop}
    (h : Cr_long_d zC ω B P) (eq : ∀ a, P a ↔ Q a) : Cr_long_d zC ω B Q := by
  obtain ⟨C,T,codes,labels,h⟩ := h
  refine ⟨C,T,codes,labels,fun α oa => ?_⟩
  obtain ⟨types,β,ob,r,down⟩ := h α oa
  exact ⟨types.congr_l _ eq,β,ob,r,fun s t st => down s t ((bp_atom_on_congr_l I eq).mpr st)⟩

/-- 先固定公式码、不可分辨元数与参数尾，再把每个输入列编成唯一的单实参数。 -/
def Cr_fixed_query_d (z : M.Models ZF) (ω B A J D : M.Domain) : Prop :=
  let K := kp_pair_l (ZF.modelsKP z)
  ∃ (a n : M.Domain) (r : List {x // M.mem x B}), M.mem n ω ∧
    ∀ x (hx : M.mem x B), ∃ q b p j,
      Wt_seq_d K (fun i => ((⟨x,hx⟩ :: r).get i).val) q ∧ Rs_pack_d K ω q b ∧ M.mem b B ∧
      Wt_seq_d K (fun _ : Fin 1 => b) p ∧ Mc_task_d K j a n p ∧ M.mem j J ∧ (M.mem j D ↔ M.mem x A)

/-- 任意实际相对可构造实数集在同一蓝图上有有限项和固定编译查询。 -/
def Cr_real_terms_d (z : M.Models ZF) (ω B S κ D : M.Domain) : Prop :=
  let J := kp_pair_l (ZF.modelsKP z)
  ∃ T C, Cr_task_domain_d J ω B C ∧
    ∀ A, M.MemberSubset A B → La_d S A →
      (∃ t : Bp_term_m J ω B κ T, ∀ x (hx : M.mem x B),
        M.mem x A ↔ Bp_mem_d J ω B κ T D (.gen (.inl ⟨x,hx⟩)) t) ∧ Cr_fixed_query_d z ω B A C D

/-- 在选定比较高度以前，由同一正规测度生成一份蓝图和完整项域。
    每个满足大小界的正则高度都从这份蓝图得到短层证书。 -/
theorem cr_measured_sharp_family_l {ω B S κ μ : M.Domain}
    (hw : M.IsOmega ω) (std : ∀ x, M.mem x ω → ∃ n, Num_d n x)
    (tc : Tc_d B S) (real : ∀ x, La_d S x → (Fn0_d ω ω x ↔ M.mem x B))
    (meas : Measurable_d I κ) (hμ : M.mem μ κ) (small : M.CardinalLessOrEqual I B μ) :
    ∃ D, Cr_long_d zC ω B (fun a => M.mem a D) ∧
      ∀ δ, M.mem δ κ → M.mem ω δ → M.IsRegularCardinal I δ → M.mem μ δ →
        Cr_sharp_club_d Z ω B δ D ∧ Cr_real_terms_d Z ω B S κ D := by
  let kp := ZF.modelsKP Z
  let kpi := ZF.models_kpi_l Z
  have oκ := meas.1.1
  obtain ⟨w, U₀, hw₀, wκ, _⟩ := meas.2
  have eq := Z.1.eq_of_same_members w ω (fun x => ⟨fun hx => hw₀.2 ω hw.1 x hx,fun hx => hw.2 w hw₀.1 x hx⟩)
  subst w
  have regular := meas.regular_l I Z
  have strong := meas.strong_limit_l I zC
  obtain ⟨V,rank⟩ := ZF.v_exists_l I Z oκ
  obtain ⟨X,lev⟩ := ja_value_exists_l S kpi κ
  have realB x (hx : M.mem x B) : Fn0_d ω ω x :=
    (real x ⟨κ,X,⟨oκ,lev⟩,ja_seed_l S kpi lev x (tc.1 B tc.2.1 x hx)⟩).mpr hx
  have wV := ZF.v_ordinal_mem_l I Z rank wκ
  have trV := v_transitive_l I rank
  obtain ⟨A,space⟩ := ZF.exists_functionSpace Z I ω ω
  have AV := ZF.v_function_space_mem_l I Z rank regular.isLimitOrdinal wV (fun _ hx => hx) space
  have BV := v_subset_mem_l I rank AV (fun x hx => (space x).mpr (fn0_function_l kp (realB x hx)))
  obtain ⟨β,U,hβ,rU,sub⟩ := (ZF.v_unfold_l I Z rank B).mp BV
  obtain ⟨γ,hγ,βγ⟩ := regular.isLimitOrdinal.2.2 β hβ
  obtain ⟨W,rW⟩ := ZF.v_exists_l I Z (oκ.mem hγ)
  have BW := (ZF.v_unfold_l I Z rW B).mpr ⟨β,U,βγ,rU,sub⟩
  have SV := v_subset_mem_l I rank (ZF.v_mem_l I Z rW rank hγ) (tc.2.2 W (v_transitive_l I rW) BW)
  let nv : Nonempty {x // M.mem x V} := ⟨⟨ω,wV⟩⟩
  obtain ⟨_,_,model,theory⟩ := zc_inaccessible_l zC hw wκ regular strong rank
  have zV := ZFC.models_zf_l (theory.membership_l I Z hw model nv)
  have cut x : M.mem x κ ↔ M.mem x V ∧ M.IsOrdinal x :=
    ⟨fun hx => ⟨ZF.v_ordinal_mem_l I Z rank hx,oκ.mem hx⟩,fun h => ZF.v_ordinal_height_l Z rank h.2 h.1⟩
  obtain ⟨nx,zX,sX,sS,all⟩ := ja_level_zf_l Z trV nv zV ⟨S,SV⟩ tc.1 oκ cut lev
  have ord := ja_ordinal_subset_l kpi tc.1 oκ lev
  have tr := ja_transitive_l S kpi tc.1 lev
  have bx := ja_seed_l S kpi lev B tc.2.1
  have reals : M.MemberSubset B X := fun x hx => ja_seed_l S kpi lev x (tc.1 B tc.2.1 x hx)
  have top (hx : M.mem κ X) : False := by
    have all := ja_level_class_l Z trV nv zV (⟨S,SV⟩ : (rt_model_l V nv).Domain) oκ cut lev
    exact KP.mem_irrefl_d kp κ ((cut κ).mpr ⟨all.1 κ hx,oκ⟩)
  have nspace := ja_rt_op_l Z hw (fun x hx => (real x ⟨κ,X,⟨oκ,lev⟩,hx⟩).symm.trans
    ⟨fn0_function_l kp,fn0_of_function_l kp⟩) tc tr nx zX (ord ω wκ) bx sX sS all
  obtain ⟨c,R,smdl,mem⟩ := smdl_membership_l I Z ⟨B,bx⟩
  let src : Smem_d I c X R := ⟨smdl,mem⟩
  have upper : ∃ β, M.mem β κ ∧ M.MemberSubset μ β ∧ M.MemberSubset ω β ∧
      ∀ δ, M.mem μ δ → M.mem ω δ → M.mem β δ := by
    rcases oκ.wellOrder.linear.compare μ hμ ω wκ with eq | mw | wm
    · exact ⟨ω,wκ,fun x hx => (eq x).mp hx,fun _ h => h,fun _ _ h => h⟩
    · exact ⟨ω,wκ,(oκ.mem wκ).transitive.memberSubset mw,fun _ h => h,fun _ _ h => h⟩
    · exact ⟨μ,hμ,fun _ h => h,(oκ.mem hμ).transitive.memberSubset wm,fun _ h _ => h⟩
  obtain ⟨β,hβ,mβ,wβ,low⟩ := upper
  obtain ⟨ν,hν,_⟩ := ZF.ordinalCardinal_existsUnique Z I (oκ.mem hβ)
  obtain ⟨f,bf⟩ := hν.2.symm Z I
  have νle : ν = β ∨ M.mem ν β := by
    rcases hν.1.1.trichotomy Z.1 (oκ.mem hβ) (KP.difference_exists_d kp) (KP.intersection_exists_d kp ν β) with eq | lt | gt
    · exact Or.inl (Z.1.eq_of_same_members ν β eq)
    · exact Or.inr lt
    · exact (hν.1.2 β gt (hν.2.symm Z I)).elim
  have νmem {d} (od : M.IsOrdinal d) (bd : M.mem β d) : M.mem ν d :=
    νle.elim (fun eq => eq.symm ▸ bd) (od.transitive β bd ν)
  obtain ⟨iω,fiω⟩ := ZF.exists_inclusionInjection Z I wβ
  have inf : M.IsInfiniteCardinal I ω ν := ⟨hν.1,ZF.exists_compositionInjection Z I fiω bf.1⟩
  obtain ⟨i,bi⟩ := small
  obtain ⟨j,ij⟩ := ZF.exists_inclusionInjection Z I mβ
  obtain ⟨k,ki⟩ := ZF.exists_compositionInjection Z I bi ij
  have bound := ZF.exists_compositionInjection Z I ki bf.1
  obtain ⟨U,H,g,C,Q,S₀,P,T,J,A₀,F,D,measure,large,en,inc,ind,family,bp,ready⟩ :=
    bp_measurable_ready_l (ZFC.models_zfdc_l zC) I hw meas (νmem oκ hβ) (c := c) (X := X) (u := B) inf bound
  obtain ⟨C',S',T',D',K',weak⟩ := wsk_exists_l I Z hw c bx
  have cap := measure.ultra.1.1 H large
  have lowH x hx := ord x (cap x hx)
  have long : Cr_long_d zC ω B (fun a => M.mem a D) :=
    ⟨_,T',weak.codes,weak.labels,fun α oa =>
      ⟨bl_types_l Z hw oκ oa src tr weak reals lowH cap family bp ind wκ en.1.1 inc,
        bl_blueprint_rank_l zC hw regular.isCardinal wκ oa en.1.1 inc src tr weak reals lowH cap family bp ind⟩⟩
  refine ⟨D,long,fun δ hδ above reg hμδ => ?_⟩
  obtain ⟨K,height⟩ := ep_height_l Z hw oκ above reg (oκ.transitive δ hδ) (νmem (oκ.mem hδ) (low δ hμδ above)) bound
    src tr ord (fun hx => top hx) reals bx measure large ready en inc
  obtain ⟨L,_,_,_,_,_,_,_,_,_,_,_,C',_,j,g',init,_,_,_,lev',jf,_,onto,bj,normal,club,_,c',R',src',bp',ind',fix⟩ :=
    height.relative_collapse_l Z lev tc oκ hw realB src weak family bp ind en.1.1 (measure.ultra.1.1 H large)
      ((oκ.mem hδ).transitive ω above) (ord ω wκ) zX nspace.1 nspace.2 sX sS all std
  obtain ⟨r,hr⟩ := ZF.exists_identityBijection zX (kp_pair_l (ZF.modelsKP zX))
    (⟨ω,ord ω wκ⟩ : (rt_model_l X nx).Domain)
  have ne : ∃ x, M.mem x B := ⟨r.val,(nspace.1.2 r).mpr hr.1.1⟩
  have tasks : Cr_task_domain_d I ω B J := ⟨C,Q,T,family.codes,family.params,family.labels,family.domain⟩
  refine ⟨⟨K,g',S,C',c',R',J,hw,above,tc,realB,ne,lev',src',tasks,club,bj.1.1,normal.1,bp',ind'⟩,?_⟩
  refine ⟨T',J,tasks,fun A sub con => ?_⟩
  have ab : M.mem A C' := la_real_set_capture_l zC hw inf reg.isCardinal
    (νmem reg.isCardinal.1 (low δ hμδ above)) realB bound tc sub con lev'
  obtain ⟨x,t,ax,tx⟩ := (onto A).mp ab
  have eq := jf.1.1.2 A x A ax (fix A ab sub)
  subst x
  have ax' := jf.1.output_mem_of_pairMember ax
  have ts : Bp_supported_d I H t.val := fun x hx =>
    (en.1.1).output_mem_of_pairMember (((init x.val).mp (t.property x hx)).choose_spec.2)
  let ext := smem_ext_l I src.1 src.2 tr Z.1
  have rel x (hx : M.mem x B) : M.PairMember I x A R ↔ M.mem x A :=
    (src.2 x A).trans ((and_iff_right (reals x hx)).trans (and_iff_right ax'))
  obtain ⟨a,n,r,hn,query⟩ := bp_packed_member_query_l Z hw oκ src tr zX nspace.1 ord reals weak family bp ind t.val ts tx
  refine ⟨⟨t.val,fun x hx => (rel x hx).symm.trans ?_⟩,⟨a,n,r,hn,fun x hx => ?_⟩⟩
  · exact (bp_mem_iff_l Z hw oκ src.1 ord reals bx weak ext family bp ind
      (.gen (.inl ⟨x,hx⟩)) t.val (fun _ h => (List.not_mem_nil h).elim) ts rfl tx).symm
  · obtain ⟨q,b,p,j,hq,pack,bB,hp,task,jJ,read⟩ := query x hx
    exact ⟨q,b,p,j,hq,pack,bB,hp,task,jJ,read.trans (rel x hx)⟩

/-- 相对类的实数恰为 B 时，选定正则高度上的短层证书与全长度项秩共用一份蓝图。 -/
theorem cr_measured_sharp_l {ω B S κ δ μ : M.Domain}
    (hw : M.IsOmega ω) (std : ∀ x, M.mem x ω → ∃ n, Num_d n x)
    (tc : Tc_d B S) (real : ∀ x, La_d S x → (Fn0_d ω ω x ↔ M.mem x B))
    (meas : Measurable_d I κ) (hδ : M.mem δ κ) (above : M.mem ω δ) (reg : M.IsRegularCardinal I δ)
    (hμ : M.mem μ δ) (small : M.CardinalLessOrEqual I B μ) :
    ∃ D, Cr_sharp_club_d Z ω B δ D ∧ Cr_long_d zC ω B (fun a => M.mem a D) := by
  obtain ⟨D,long,family⟩ := cr_measured_sharp_family_l zC hw std tc real meas (meas.1.1.transitive δ hδ μ hμ) small
  exact ⟨D,(family δ hδ above reg hμ).1,long⟩

/-- 在同一个 ZFC 模型内，从可测基数实际构造全部实数的 sharp。
    全部实数及其大小界由该模型重新计算。 -/
theorem cr_baire_sharp_l {ω κ : M.Domain} (hw : M.IsOmega ω)
    (std : ∀ x, M.mem x ω → ∃ n, Num_d n x) (meas : Measurable_d I κ) :
    ∃ B μ D, Baire_d I ω B ∧ M.mem μ κ ∧ M.CardinalLessOrEqual I B μ ∧
      Cr_long_d zC ω B (fun a => M.mem a D) ∧
      ∀ δ, M.mem δ κ → M.mem ω δ → M.IsRegularCardinal I δ → M.mem μ δ → Cr_sharp_club_d Z ω B δ D := by
  obtain ⟨B,space⟩ := baire_exists_l I Z hw
  obtain ⟨T,product⟩ := ZF.exists_cartesianProduct Z I ω ω
  have self : M.CardinalLessOrEqual I ω ω := ZF.exists_inclusionInjection Z I (fun _ h => h)
  have infinite : M.IsInfiniteCardinal I ω ω := ⟨ZF.omega_cardinal_l I Z hw,self⟩
  have size := ZF.infinite_product_l I Z hw infinite self self product
  obtain ⟨w,_,hw₀,wκ,_⟩ := meas.2
  have eq := Z.1.eq_of_same_members w ω (fun x => ⟨hw₀.2 ω hw.1 x,hw.2 w hw₀.1 x⟩)
  have above : M.mem ω κ := eq ▸ wκ
  obtain ⟨P,power⟩ := ZF.exists_powerSet Z T
  obtain ⟨μ,hμ,g,hg⟩ := ZF.strong_power_bound_l I Z (meas.strong_limit_l I zC) above size power
  have sub : M.MemberSubset B P := by
    intro x hx
    have fn := (space.2 x).mp hx
    apply (power x).mpr
    intro p hp
    obtain ⟨i,v,code⟩ := fn.1.1 p hp
    have iv : M.PairMember I i v x := ⟨p,code,hp⟩
    exact (product p).mpr ⟨i,fn.input_mem_of_pairMember iv,v,fn.output_mem_of_pairMember iv,code⟩
  obtain ⟨f,hf⟩ := ZF.exists_inclusionInjection Z I sub
  have bound := ZF.exists_compositionInjection Z I hf hg
  obtain ⟨S,tc⟩ := ZF.tc_exists_l I Z B
  have real x (_ : La_d S x) : Fn0_d ω ω x ↔ M.mem x B :=
    ⟨fun h => (space.2 x).mpr (fn0_function_l (ZF.modelsKP Z) h),
      fun h => fn0_of_function_l (ZF.modelsKP Z) ((space.2 x).mp h)⟩
  obtain ⟨D,long,read⟩ := cr_measured_sharp_family_l zC hw std tc real meas hμ bound
  exact ⟨B,μ,D,space,hμ,bound,long,fun δ hδ hω reg hμδ => (read δ hδ hω reg hμδ).1⟩

/-- 条件是字母有界的二重有限列，因而原全乘积本身已满足小强迫的大小界。 -/
private theorem cr_product_small_l {ω A P R ρ κ : M.Domain} (hw : M.IsOmega ω)
    (product : Fp_product_d Z ω A P R) (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (hρ : M.mem ρ κ)
    (bound : ∀ i a, Entry_d M i a A → M.MemberSubset a ρ) :
    ∃ μ, M.mem μ κ ∧ M.CardinalLessOrEqual I P μ := by
  obtain ⟨μ,hμ,inf,small,_⟩ := ZF.common_cardinal_l I Z hκ wκ hρ hρ
  obtain ⟨S,rows⟩ := ZF.fseq_space_exists_l I Z hw ρ
  obtain ⟨C,blocks⟩ := ZF.fseq_space_exists_l I Z hw S
  have sub : M.MemberSubset P C := by
    intro p hp
    obtain ⟨n,hn,block⟩ := (product.conditions p).mp hp
    refine (blocks p).mpr ⟨n,hn,block.function,block.domain,fun i hi => ?_⟩
    obtain ⟨s,is⟩ := (block.domain i).mp hi
    obtain ⟨a,j,ia,hj,row⟩ := block.coordinates i s is
    refine ⟨s,(rows s).mpr ⟨j,hj,row.1,row.2.1,fun k hk => ?_⟩,is⟩
    obtain ⟨x,hx,kx⟩ := row.2.2 k hk
    exact ⟨x,bound i a ia x hx,kx⟩
  obtain ⟨f,hf⟩ := ZF.exists_inclusionInjection Z I sub
  obtain ⟨g,hg⟩ := ZF.fseq_bound_l I Z hw inf (ZF.fseq_bound_l I Z hw inf small rows) blocks
  exact ⟨μ,hμ,ZF.exists_compositionInjection Z I hf hg⟩

/-- 在实际小强迫扩张中保留可测基数，并返回旧正规测度的精确提升。 -/
theorem cr_small_measure_l {ω P R d μ κ : M.Domain} (hw : M.IsOmega ω)
    (O : Cond_order_d M P R d) (hμ : M.mem μ κ) (small : M.CardinalLessOrEqual I P μ)
    (meas : Measurable_d I κ) {G : M.Domain → Prop} (gen : Generic_d M P R d G)
    (e : M.Domain → (extension_l M Z P R d G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z P R d G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M P R d G a (e a)) :
    let E := extension_l M Z P R d G
    let z := preserves_zf_l O Z gen
    Measurable_d (kp_pair_l (ZF.modelsKP z)) (e κ) ∧
    ∃ U V, Nm_measure_d κ U ∧ Nm_measure_d (e κ) V ∧
      (∀ X, E.mem X V ↔ E.MemberSubset X (e κ) ∧ ∃ Y, M.mem Y U ∧ E.MemberSubset (e Y) X) ∧
      (∀ Y, E.mem (e Y) V ↔ M.mem Y U) := by
  let E := extension_l M Z P R d G
  let z := preserves_zf_l O Z gen
  obtain ⟨w,_,hw',wκ,_,_,_⟩ := meas.2
  have eq := Z.1.eq_of_same_members w ω (fun x => ⟨fun hx => hw'.2 ω hw.1 x hx,fun hx => hw.2 w hw'.1 x hx⟩)
  subst w
  obtain ⟨b,hb⟩ := gen.inhabited
  obtain ⟨j,ck,_,_⟩ := check_map_l O Z gen hb
  have eq : j = e := funext fun a => (gval_check_map_l O Z gen hb j ck a (e a)).mp (ground a)
  subst j
  have cap := small_cardinal_l O zC gen hw wκ hμ small hb e ei ef ck meas.1
  have hwE := image_omega_l (hEN := z.1) e ei ef Z (internal_foundation_l O Z gen) hw
    (fun T => KP.difference_exists_d (ZF.modelsKP z) T (e ω))
  obtain ⟨U,hu,hn,hc,hr⟩ := measurable_normal_l I (ZFC.models_zfdc_l zC) meas
  have nm : Nm_measure_d κ U := ⟨hu,hn,hc,hr⟩
  obtain ⟨f,hf⟩ := small
  obtain ⟨V,nm',basis,trace⟩ := sm_measure_l zC O gen hb ei ef ck hμ hf meas.1.1 nm
  exact ⟨⟨cap,e ω,V,hwE,(image_member_l e ei ef).mpr wκ,nm'.ultra,nm'.nonprincipal,nm'.complete⟩,
    U,V,nm,nm',basis,trace⟩

private theorem cr_standard_image_l {N : Structure.{u}} (ZM : Extensional M) (ZN : Extensional N)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {ω : M.Domain} (std : ∀ x, M.mem x ω → ∃ n, Num_d n x) :
    ∀ x, N.mem x (e ω) → ∃ n, Num_d n x := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := (ef ω x).mp hx
  obtain ⟨n,hn⟩ := std a ha
  let ρ : Env M 1 := ⟨fun _ => a,fun _ => a⟩
  exact ⟨n,(pc_num_sat_l ZN n (image_env_l e ρ) .newest).mp
    ((delta0_image_l e ei ef (pc_num_delta_l n (.newest : Term 1)) ρ).mp ((pc_num_sat_l ZM n ρ .newest).mpr hn))⟩

/-- 小扩张中直接生产包含全部新增实数参数的测度 sharp，不先选择对称实数并。 -/
theorem cr_small_baire_sharp_l {ω P R μ κ : M.Domain} (hw : M.IsOmega ω)
    (std : ∀ x, M.mem x ω → ∃ n, Num_d n x)
    (O : Cond_order_d M P R P) (hμ : M.mem μ κ) (small : M.CardinalLessOrEqual I P μ)
    (meas : Measurable_d I κ) {G : M.Domain → Prop} (gen : Generic_d M P R P G)
    (e : M.Domain → (extension_l M Z P R P G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z P R P G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M P R P G a (e a)) :
    let E := extension_l M Z P R P G
    let ZE := preserves_zf_l O Z gen
    let J := kp_pair_l (ZF.modelsKP ZE)
    ∃ B ν D, Baire_d J (e ω) B ∧ E.mem ν (e κ) ∧ E.CardinalLessOrEqual J B ν ∧
      Cr_long_d (preserves_zfc_l O zC gen) (e ω) B (fun r => E.mem r D) ∧
      ∀ δ, E.mem δ (e κ) → E.mem (e ω) δ → E.IsRegularCardinal J δ → E.mem ν δ →
        Cr_sharp_club_d ZE (e ω) B δ D := by
  let ZE := preserves_zf_l O Z gen
  have w := image_omega_l (hEN := ZE.1) e ei ef Z (internal_foundation_l O Z gen) hw
    (fun T => KP.difference_exists_d (ZF.modelsKP ZE) T (e ω))
  have m := (cr_small_measure_l zC hw O hμ small meas gen e ei ef ground).1
  exact cr_baire_sharp_l (preserves_zfc_l O zC gen) w (cr_standard_image_l Z.1 ZE.1 e ei ef std) m

/-- 原对称实数并名字给出固定的完整蓝图，所有合格的比较高度使用这一份蓝图。 -/
theorem cr_symmetric_sharp_family_l {ω A P R W σ ρ κ : M.Domain}
    (name : Rp_name_d Z ω A P σ) (hw : M.IsOmega ω) (std : ∀ x, M.mem x ω → ∃ n, Num_d n x)
    (fa : M.IsSetFunctionFromTo I A ω W) (product : Fp_product_d Z ω A P R)
    {G : M.Domain → Prop} (gen : Generic_d M P R P G)
    (e : M.Domain → (extension_l M Z P R P G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z P R P G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M P R P G a (e a))
    (hρκ : M.mem ρ κ) (bound : ∀ i a, Entry_d M i a A → M.MemberSubset a ρ)
    (groundMeasure : Measurable_d I κ)
    {B μ : (extension_l M Z P R P G).Domain} (value : Qval_d M P R P G σ B) :
    let E := extension_l M Z P R P G
    let z := preserves_zf_l (product.order_l Z) Z gen
    let K := kp_pair_l (ZF.modelsKP z)
    E.mem μ (e κ) → E.CardinalLessOrEqual K B μ →
    ∃ D, Cr_long_d (preserves_zfc_l (product.order_l Z) zC gen) (e ω) B (fun a => E.mem a D) ∧
      ∀ δ, E.mem δ (e κ) → E.mem (e ω) δ → E.IsRegularCardinal K δ → E.mem μ δ →
        Cr_sharp_club_d z (e ω) B δ D := by
  let E := extension_l M Z P R P G
  let z := preserves_zf_l (product.order_l Z) Z gen
  let K := kp_pair_l (ZF.modelsKP z)
  dsimp only
  intro hμ small
  obtain ⟨w,_,hw₀,wκ,_⟩ := groundMeasure.2
  have eq := Z.1.eq_of_same_members w ω (fun x => ⟨hw₀.2 ω hw.1 x,hw.2 w hw₀.1 x⟩)
  obtain ⟨ν,hν,smallP⟩ := cr_product_small_l zC hw product groundMeasure.1.1 (eq ▸ wκ) hρκ bound
  have meas := (cr_small_measure_l zC hw (product.order_l Z) hν smallP groundMeasure gen e ei ef ground).1
  obtain ⟨e',ground',hw',real⟩ := name.no_new_reals_l Z hw fa product gen value
  have eq : e' = e := funext fun a => (ground' a).unique_l (product.order_l Z) Z gen (ground a)
  subst e'
  obtain ⟨S,tc⟩ := ZF.tc_exists_l K z B
  have std' := cr_standard_image_l Z.1 z.1 e ei ef std
  obtain ⟨D,long,read⟩ := cr_measured_sharp_family_l
    (preserves_zfc_l (product.order_l Z) zC gen) hw' std' tc (real S tc) meas hμ small
  exact ⟨D,long,fun δ hδ hω reg hμδ => (read δ hδ hω reg hμδ).1⟩

/-- 对称实数并在指定高度上的短层 sharp 及其外部全长度良基性证书。 -/
theorem cr_symmetric_sharp_l {ω A P R W σ ρ κ : M.Domain}
    (name : Rp_name_d Z ω A P σ) (hw : M.IsOmega ω) (std : ∀ x, M.mem x ω → ∃ n, Num_d n x)
    (fa : M.IsSetFunctionFromTo I A ω W) (product : Fp_product_d Z ω A P R)
    {G : M.Domain → Prop} (gen : Generic_d M P R P G)
    (e : M.Domain → (extension_l M Z P R P G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z P R P G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M P R P G a (e a))
    (hρκ : M.mem ρ κ) (bound : ∀ i a, Entry_d M i a A → M.MemberSubset a ρ)
    (groundMeasure : Measurable_d I κ)
    {B δ μ : (extension_l M Z P R P G).Domain} (value : Qval_d M P R P G σ B) :
    let E := extension_l M Z P R P G
    let z := preserves_zf_l (product.order_l Z) Z gen
    let K := kp_pair_l (ZF.modelsKP z)
    E.mem δ (e κ) → E.mem (e ω) δ → E.IsRegularCardinal K δ →
    E.mem μ δ → E.CardinalLessOrEqual K B μ →
    ∃ D, Cr_sharp_club_d z (e ω) B δ D ∧
      Cr_long_d (preserves_zfc_l (product.order_l Z) zC gen) (e ω) B (fun a => E.mem a D) := by
  dsimp only
  intro hδ above reg hμ small
  have δκ := image_ordinal_l e ei ef Z.1
    (internal_foundation_l (product.order_l Z) Z gen) groundMeasure.1.1
  obtain ⟨D,long,family⟩ := cr_symmetric_sharp_family_l zC name hw std fa product gen e ei ef ground
    hρκ bound groundMeasure value (δκ.transitive δ hδ μ hμ) small
  exact ⟨D,family δ hδ above reg hμ,long⟩

/-- 在原全乘积上，对检查任务码的 sharp 判定由空顶条件读出。 -/
theorem cr_sharp_top_read_l {ω A P R W σ δ o c σw σδ σc : M.Domain}
    (name : Rp_name_d Z ω A P σ) (hw : M.IsOmega ω)
    (fa : M.IsSetFunctionFromTo I A ω W) (product : Fp_product_d Z ω A P R)
    (empty : ∀ x, ¬ M.mem x o) (cw : Check_d M o ω σw) (cd : Check_d M o δ σδ) (cc : Check_d M o c σc)
    {G : M.Domain → Prop} (gen : Generic_d M P R P G)
    (j : M.Domain → (extension_l M Z P R P G).Domain)
    (ground : ∀ a, Gval_d M P R P G a (j a))
    {B D H g : (extension_l M Z P R P G).Domain} (Bv : Qval_d M P R P G σ B)
    (reg : (extension_l M Z P R P G).IsRegularCardinal (kp_pair_l (ZF.modelsKP (preserves_zf_l (product.order_l Z) Z gen))) (j δ))
    (cert : Cr_sharp_at_d (preserves_zf_l (product.order_l Z) Z gen) (j ω) B (j δ) D H g) :
    Forces_d M P R P (cr_sharp_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
      (⟨fun i => [σw,σ,σδ,σc].get i,fun _ => σ⟩ : Env M 4) o ↔
      (extension_l M Z P R P G).mem (j c) D := by
  let N := extension_l M Z P R P G
  let O := product.order_l Z
  let z := preserves_zf_l O Z gen
  obtain ⟨ho,top⟩ := product.empty_top_l Z hw empty
  obtain ⟨p,hp⟩ := gen.inhabited
  have go := gen.upward p o hp ho (top p (gen.proper p hp).1)
  obtain ⟨i,check,_,_⟩ := check_map_l O Z gen go
  have eq : i = j := funext fun a => (gval_check_map_l O Z gen go i check a (j a)).mp (ground a)
  subst i
  let ρ : Env M 4 := ⟨fun i => [σw,σ,σδ,σc].get i,fun _ => σ⟩
  let η : Env N 4 := ⟨fun i => [j ω,B,j δ,j c].get i,fun _ => B⟩
  have params : ∀ i, ρ.bound i = σ ∨ ∃ x, Check_d M o x (ρ.bound i) :=
    Fin.cases (Or.inr ⟨ω,cw⟩) (Fin.cases (Or.inl rfl) (Fin.cases (Or.inr ⟨δ,cd⟩) (Fin.cases (Or.inr ⟨c,cc⟩) (fun i => Fin.elim0 i))))
  have values : ∀ i, Qval_d M P R P G (ρ.bound i) (η.bound i) :=
    Fin.cases (check ω _ cw) (Fin.cases Bv (Fin.cases (check δ _ cd) (Fin.cases (check c _ cc) (fun i => Fin.elim0 i))))
  let φ := cr_sharp_m (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)
  have sat : Formula.satisfies η φ ↔ Cr_sharp_d z (j ω) B (j δ) (j c) := cr_sharp_sat_l z η ..
  obtain ⟨S,X,c₀,R,J,hw',above,tc,_,_,lev,src,tasks,club,_,_,bp,ind⟩ := cert
  exact (name.top_truth_l Z hw fa.1 product empty gen φ (cr_sharp_m_freeClosed _ _ _ _ rfl rfl rfl rfl) ρ params η values).trans
    (sat.trans (cr_sharp_read_l z hw' above reg tc lev src club ind tasks bp (j c)))

end YesMetaZFC.SetTheory.Stationary

