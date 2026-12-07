import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingPool
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureComplementChecks

/-! # 有限支撑、集中截面和测度前缀的逐项输运 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (ZN : N.Models ZF)
variable (e : M.Domain → N.Domain) (ei : Function.Injective e)
variable (ef : ∀ a x, N.mem x (e a) ↔ ∃ d, M.mem d a ∧ e d = x)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)

include Z ZN ei ef in
theorem rq_fn_image_l (D X f : M.Domain) : Fn0_d D X f ↔ Fn0_d (e D) (e X) (e f) := by
  let ξ : Env M 3 := ⟨fun i => [D,X,f].get i,fun _ => f⟩
  exact (fn0_sat_l Z.1 ξ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((delta0_image_l e ei ef (fn0_delta_l ..) ξ).trans (fn0_sat_l ZN.1 _ _ _ _))

include Z ZN ei ef in
/-- 内部有限维数上的全部实际支撑都来自原地面。 -/
theorem rq_words_image_l {ω n P X : M.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (nw : M.mem n ω) (xx : Rq_words_d n P X) :
    Rq_words_d (e n) (e P) (e X) := by
  intro v
  constructor
  · intro xv
    obtain ⟨a,ax,rfl⟩ := (ef X v).mp xv
    exact (rq_fn_image_l Z ZN e ei ef n P a).mp ((xx a).mp ax)
  · intro fv
    obtain_dep ⟨k,a,_,fa,kn,av⟩ := image_finite_function_pull_l Z ZN e ei ef hw hw'
      ((image_member_l e ei ef).mpr nw) (fn0_function_l (ZF.modelsKP ZN) fv)
    have eq := ei kn
    subst k
    exact (ef X v).mpr ⟨a,(xx a).mpr (fn0_of_function_l (ZF.modelsKP Z) fa),av⟩

include Z ZN ei ef in
/-- 同一对坐标的实际配对图在旧图之间双向绝对。 -/
theorem rq_zip_image_l {s v q : M.Domain} (fs : M.IsSetRelation I s)
    (fv : M.IsSetRelation I v) (fq : M.IsSetRelation I q) :
    Td_zip_d s v q ↔ Td_zip_d (e s) (e v) (e q) := by
  have en := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  constructor
  · intro z i p
    constructor
    · intro ip
      obtain_dep ⟨i₀,p₀,h,rfl,rfl⟩ := (image_entries_l e ef fq i p).mp ip
      obtain_dep ⟨a,b,ia,ib,ab⟩ := (z i₀ p₀).mp h
      exact ⟨e a,e b,(en i₀ a s).mp ia,(en i₀ b v).mp ib,image_kpair_l e ef ab⟩
    · rintro ⟨a,b,ia,ib,ab⟩
      obtain_dep ⟨i₀,a₀,ia₀,rfl,rfl⟩ := (image_entries_l e ef fs i a).mp ia
      obtain_dep ⟨i₁,b₀,ib₀,eq,rfl⟩ := (image_entries_l e ef fv (e i₀) b).mp ib
      have same := ei eq
      subst i₁
      obtain ⟨p₀,ab₀⟩ := (I).total a₀ b₀
      have eq := kpair_unique_l N ZN.1 (image_kpair_l e ef ab₀) ab
      exact eq ▸ (en i₀ p₀ q).mp ((z i₀ p₀).mpr ⟨a₀,b₀,ia₀,ib₀,ab₀⟩)
  · intro z i p
    constructor
    · intro ip
      obtain_dep ⟨a,b,ia,ib,ab⟩ := (z (e i) (e p)).mp ((en i p q).mp ip)
      obtain_dep ⟨j,a₀,ia₀,eq,rfl⟩ := (image_entries_l e ef fs (e i) a).mp ia
      obtain_dep ⟨k,b₀,ib₀,eq',rfl⟩ := (image_entries_l e ef fv (e i) b).mp ib
      have same := ei eq
      have same' := ei eq'
      subst j k
      obtain ⟨p₀,pr⟩ := (I).total a₀ b₀
      have ep := ei (kpair_unique_l N ZN.1 (image_kpair_l e ef pr) ab)
      exact ⟨a₀,b₀,ia₀,ib₀,ep ▸ pr⟩
    · rintro ⟨a,b,ia,ib,ab⟩
      exact (en i p q).mpr ((z (e i) (e p)).mpr
        ⟨e a,e b,(en i a s).mp ia,(en i b v).mp ib,image_kpair_l e ef ab⟩)

include Z in
/-- 原树在一个有限真实词上的截面由分离给出。 -/
theorem rq_tag_section_l (n Q X T s : M.Domain) : ∃ E, Td_tag_section_d n Q X T s E := by
  let ρ : Env M 4 := ⟨fun i => [s,T,n,Q].get i,fun _ => s⟩
  let φ : UnarySchema 4 := {code := closedₛ (Formula.existsMem (.bound 2)
    (.conj (fn0_m (.bound 4) (.bound 5) .newest) (td_zip_m (.bound 2) (.bound 1) .newest)))}
  obtain_dep ⟨E,sep⟩ := ZF.separation_exists_d Z φ ρ X
  refine ⟨E,fun v => (sep v).trans (and_congr_right fun _ => ?_)⟩
  simp only [schema_read, φ,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,fn0_sat_l Z.1,td_zip_sat_l Z.1]
  rfl

include Z ZN ei ef in
/-- 截面只量化原树节点和固定维数的支撑，故提升的截面恰是原截面的像。 -/
theorem rq_tag_section_image_l {n P X Q T s E : M.Domain}
    (fs : M.IsSetRelation I s) (xx : Rq_words_d n P X) (sec : Td_tag_section_d n Q X T s E) :
    Td_tag_section_d (e n) (e Q) (e X) (e T) (e s) (e E) := by
  let kp := ZF.modelsKP Z
  intro v
  constructor
  · intro ve
    obtain ⟨a,ae,rfl⟩ := (ef E v).mp ve
    obtain_dep ⟨ax,q,qt,fq,z⟩ := (sec a).mp ae
    exact ⟨(image_member_l e ei ef).mpr ax,e q,(image_member_l e ei ef).mpr qt,
      (rq_fn_image_l Z ZN e ei ef n Q q).mp fq,
      (rq_zip_image_l Z ZN e ei ef fs (fn0_function_l kp ((xx a).mp ax)).1.1 (fn0_function_l kp fq).1.1).mp z⟩
  · rintro ⟨vx,q,qt,fq,z⟩
    obtain ⟨a,ax,rfl⟩ := (ef X v).mp vx
    obtain ⟨q₀,qt₀,rfl⟩ := (ef T q).mp qt
    have fq₀ := (rq_fn_image_l Z ZN e ei ef n Q q₀).mpr fq
    have zip := (rq_zip_image_l Z ZN e ei ef fs
      (fn0_function_l kp ((xx a).mp ax)).1.1 (fn0_function_l kp fq₀).1.1).mpr z
    exact (image_member_l e ei ef).mpr ((sec a).mpr ⟨ax,q₀,qt₀,fq₀,zip⟩)

include Z ZN ei ef in
/-- 指定有限词上的集中性由原截面上的测度判定双向给出。 -/
theorem rq_concentrates_image_l {n P X Q T s U : M.Domain} {U' : N.Domain}
    (fs : M.IsSetRelation I s) (xx : Rq_words_d n P X) (u : FilterZF.IsFilter_d (ℳ := M) X U)
    (base : ∀ C, N.mem C U' ↔ N.MemberSubset C (e X) ∧ ∃ A, M.mem A U ∧ N.MemberSubset (e A) C) :
    (∃ E, M.mem E U ∧ Td_tag_section_d n Q X T s E) ↔
      ∃ E, N.mem E U' ∧ Td_tag_section_d (e n) (e Q) (e X) (e T) (e s) E := by
  obtain_dep ⟨E,sec⟩ := rq_tag_section_l Z n Q X T s
  have z := rq_tag_section_image_l Z ZN e ei ef fs xx sec
  have mem := rq_basis_image_mem_l e ei ef (B := E) u base
  refine ⟨fun ⟨D,du,d⟩ => ⟨e E,mem.mp (Z.1.eq_of_same_members D E
    (fun v => (d v).trans (sec v).symm) ▸ du),z⟩,?_⟩
  rintro ⟨D,du,d⟩
  exact ⟨E,mem.mpr (ZN.1.eq_of_same_members D (e E) (fun v => (d v).trans (z v).symm) ▸ du),sec⟩

include Z ZN ei ef in
/-- 实际前缀图在扩张中仍读取精确的同一前缀。 -/
theorem rq_prefix_law_image_l {X Y t : M.Domain}
    (ft : Fn0_d Y X t)
    (law : ∀ a b, Rd_entry_d a b t ↔ M.mem a Y ∧ M.mem b X ∧ M.MemberSubset b a) :
    ∀ a b, Rd_entry_d a b (e t) ↔ N.mem a (e Y) ∧ N.mem b (e X) ∧ N.MemberSubset b a := by
  have nf := fn0_function_l (ZF.modelsKP ZN) ((rq_fn_image_l Z ZN e ei ef Y X t).mp ft)
  have edge := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) ZN.1
  intro a b
  constructor
  · intro ab
    have ay := nf.input_mem_of_pairMember ab
    have bx := nf.output_mem_of_pairMember ab
    obtain ⟨a₀,_,rfl⟩ := (ef Y a).mp ay
    obtain ⟨b₀,_,rfl⟩ := (ef X b).mp bx
    exact ⟨ay,bx,(image_subset_iff_l e ei ef).mpr (((law a₀ b₀).mp ((edge a₀ b₀ t).mpr ab)).2.2)⟩
  · rintro ⟨ay,bx,ba⟩
    obtain ⟨a₀,ay₀,rfl⟩ := (ef Y a).mp ay
    obtain ⟨b₀,bx₀,rfl⟩ := (ef X b).mp bx
    exact (edge a₀ b₀ t).mp ((law a₀ b₀).mpr ⟨ay₀,bx₀,(image_subset_iff_l e ei ef).mp ba⟩)

include Z ZN ei ef in
/-- 原有限支撑上的协调检验等价于提升池在同一前缀图上的协调检验。 -/
theorem rq_project_image_l {ω P n m X Y U V : M.Domain} {U' V' : N.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (nw : M.mem n ω) (mw : M.mem m ω)
    (nm : M.MemberSubset n m) (xx : Rq_words_d n P X) (yy : Rq_words_d m P Y)
    (u : FilterZF.IsFilter_d (ℳ := M) X U) (v : FilterZF.IsFilter_d (ℳ := M) Y V)
    (u' : FilterZF.Maximal_d (ℳ := N) (e X) U') (v' : FilterZF.Maximal_d (ℳ := N) (e Y) V')
    (ub : ∀ B, N.mem B U' ↔ N.MemberSubset B (e X) ∧ ∃ A, M.mem A U ∧ N.MemberSubset (e A) B)
    (vb : ∀ B, N.mem B V' ↔ N.MemberSubset B (e Y) ∧ ∃ A, M.mem A V ∧ N.MemberSubset (e A) B) :
    Rq_project_at_d P n m U V ↔ Rq_project_at_d (e P) (e n) (e m) U' V' := by
  have sx := (rq_words_l Z).mp xx
  have sy := (rq_words_l Z).mp yy
  have sx' := (rq_words_l ZN).mp (rq_words_image_l Z ZN e ei ef hw hw' nw xx)
  have sy' := (rq_words_l ZN).mp (rq_words_image_l Z ZN e ei ef hw hw' mw yy)
  obtain_dep ⟨t,ft,law⟩ := rq_prefix_map_l Z nm sx sy
  have law' := rq_prefix_law_image_l Z ZN e ei ef ft law
  exact (rq_project_iff_push_l Z sx sy u law).trans
    ((show Ed_push_d Y X V t U ↔ Ed_push_d (e Y) (e X) V' (e t) U' from
      ⟨fun push => rq_push_image_l Z ZN e ei ef ft push v' u' vb ub,
        rq_push_reflect_l Z ZN e ei ef v u vb ub⟩).trans
      (rq_project_iff_push_l ZN sx' sy' u'.1 law').symm)

end YesMetaZFC.SetTheory.LargeCardinal
