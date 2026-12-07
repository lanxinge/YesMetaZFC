import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureOrdinalQuotient
import YesMetaZFC.Model.Forcing.Ground.SmallMeasureRepresentatives

section _merged_0_MeasureForcingQuotient
/-! # 小强迫保持规范序数商的序型和旧代表标签 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {B R b κ U : M.Domain} {G : M.Domain → Prop}
variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "E" => extension_l M Z B R B G

private set_predicate Rq_lifted_quotient_row_d / rq_lifted_quotient_row_m (θ V A q f a) in M :=
  ⟪∃ g ∈ A, rd_entry0_sat_l(g,a,q) ∧ Rp_eq_d(θ,V,f,g)⟫

/-- 在实际小扩张中，全部新增代表仍可使用原序型的序数标签。
    旧代表的标签逐点等于规范名称的像。 -/
theorem rq_forcing_quotient_l (O : Cond_order_d M B R B) (gen : Generic_d M B R B G)
    (hb : G b) {e : M.Domain → (E).Domain} (ei : Function.Injective e)
    (ef : ∀ a x, (E).mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R B G t (e a))
    {D θ A δ q μ k : M.Domain} (hμ : M.mem μ κ) (size : M.IsSetInjectionFromTo I k B μ)
    (ultra : FilterZF.Maximal_d (ℳ := M) D U) (complete : Ed_complete_d κ D U)
    (h : Rq_ordinal_quotient_d Z D θ U A δ q) :
    let ZE := preserves_zf_l O Z gen
    ∃ V A' q', FilterZF.Maximal_d (ℳ := E) (e D) V ∧ Ed_complete_d (e κ) (e D) V ∧
      (∀ X, (E).mem X V ↔ (E).MemberSubset X (e D) ∧ ∃ C, M.mem C U ∧ (E).MemberSubset (e C) X) ∧
      Rq_ordinal_quotient_d ZE (e D) (e θ) V A' (e δ) q' ∧
      (∀ g a, Rd_entry_d g a q ↔ Rd_entry_d (e g) (e a) q') := by
  let XE := E
  let ZE := preserves_zf_l O Z gen
  let kp := ZF.modelsKP Z
  let ke := ZF.modelsKP ZE
  let J := kp_pair_l ke
  have mem {a c} := image_member_l e ei ef (a := a) (b := c)
  have entry a v f := image_entry_iff_l e ei ef (KP.exists_pair kp) ZE.1 a v f
  have moved {a X Y} (fn : M.IsSetFunctionFromTo I a X Y) :=
    image_function_l (hEN := ZE.1) (hPN := KP.exists_pair ke) e ei ef fn
  obtain_dep ⟨V,v,comp,basis,trace⟩ := sm_complete_l CM O gen hb ei ef ec hμ size ultra complete
  have base := v.1.base_l
  have oq := image_ordinal_l e ei ef Z.1 (internal_foundation_l O Z gen) h.ordinal
  obtain_dep ⟨A',space⟩ := ZF.exists_functionSpace ZE J (e D) (e θ)
  have large {P : M.Domain → Prop} {P' : XE.Domain → Prop} (p : ∀ i, P i ↔ P' (e i)) :
      (∃ C, M.mem C U ∧ ∀ i, M.mem i C → P i) ↔ ∃ C, XE.mem C V ∧ ∀ i, XE.mem i C → P' i := by
    constructor
    · rintro ⟨C,cU,read⟩
      refine ⟨e C,(trace C).mpr cU,fun i ic => ?_⟩
      obtain ⟨a,ac,rfl⟩ := (ef C i).mp ic
      exact (p a).mp (read a ac)
    · rintro ⟨C,cV,read⟩
      obtain_dep ⟨_,L,lU,lc⟩ := (basis C).mp cV
      exact ⟨L,lU,fun i il => (p i).mpr (read (e i) (lc (e i) (mem.mpr il)))⟩
  have eq_read g f : Rp_eq_d θ U g f ↔ Rp_eq_d (e θ) V (e g) (e f) := large (fun i => by
    constructor
    · rintro ⟨a,aθ,ig,if'⟩
      exact ⟨e a,mem.mpr aθ,(entry i a g).mp ig,(entry i a f).mp if'⟩
    · rintro ⟨a,aθ,ig,if'⟩
      obtain ⟨b,bθ,rfl⟩ := (ef θ a).mp aθ
      exact ⟨b,bθ,(entry i b g).mpr ig,(entry i b f).mpr if'⟩)
  have lt_read g f : (∃ C, M.mem C U ∧ ∀ i, M.mem i C → Rq_point_d θ g f i) ↔
      ∃ C, XE.mem C V ∧ ∀ i, XE.mem i C → Rq_point_d (e θ) (e g) (e f) i := large (fun i => by
    constructor
    · rintro ⟨a,aθ,b,bθ,ig,if',ab⟩
      exact_pack ⟨e a,mem.mpr aθ,e b,mem.mpr bθ,(entry i a g).mp ig,(entry i b f).mp if',mem.mpr ab⟩
    · rintro ⟨a,aθ,b,bθ,ig,if',ab⟩
      obtain ⟨a₀,aθ₀,rfl⟩ := (ef θ a).mp aθ
      obtain ⟨b₀,bθ₀,rfl⟩ := (ef θ b).mp bθ
      exact_pack ⟨a₀,aθ₀,b₀,bθ₀,(entry i a₀ g).mpr ig,(entry i b₀ f).mpr if',mem.mp ab⟩)
  have normal {f} (ff : XE.IsSetFunctionFromTo J f (e D) (e θ)) :
      ∃ g, M.mem g A ∧ Rp_eq_d (e θ) V f (e g) := by
    obtain_dep ⟨g,C,gg,cU,read⟩ := sm_normalize_l CM O gen hb ei ef ec hμ size ultra complete ff
    refine ⟨g,(h.space g).mpr gg,e C,(trace C).mpr cU,fun i ic => ?_⟩
    obtain ⟨a,ac,rfl⟩ := (ef C i).mp ic
    obtain_dep ⟨b,bθ,ab⟩ := gg.2.2 a (ultra.1.1 C cU a ac)
    exact ⟨e b,mem.mpr bθ,read a b ac ab,(entry a b g).mp ab⟩
  let ρ : Env XE 4 := ⟨fun i => [e q,e A,V,e θ].get i,fun _ => e θ⟩
  let φ : BinarySchema 4 := {code := closedₛ (rq_lifted_quotient_row_m (.bound 5) (.bound 4) (.bound 3)
    (.bound 2) (.bound 1) .newest)}
  have sat f a : φ.denote ρ f a ↔ Rq_lifted_quotient_row_d (e θ) V (e A) (e q) f a :=
    readₛ rq_lifted_quotient_row_sat_l ZE.1 ..
  obtain_dep ⟨q',qf,law⟩ := ZF.exists_setFunctionFromTo_of_denote ZE J φ ρ (source := A') (target := e δ)
    (fun f fA => by
      obtain_dep ⟨g,gA,eq⟩ := normal ((space f).mp fA)
      obtain_dep ⟨a,_,ga⟩ := h.function.2.2 g gA
      exact ⟨e a,(sat f (e a)).mpr ⟨e g,mem.mpr gA,(entry g a q).mp ga,eq⟩⟩)
    (fun f fA a b fa fb => by
      obtain_dep ⟨g,gA,ga,fg⟩ := (sat f a).mp fa
      obtain_dep ⟨j,jA,jb,fj⟩ := (sat f b).mp fb
      obtain ⟨g,gA,rfl⟩ := (ef A g).mp gA
      obtain ⟨j,jA,rfl⟩ := (ef A j).mp jA
      obtain ⟨a,aδ,rfl⟩ := (ef δ a).mp ((moved h.function).output_mem_of_pairMember ga)
      obtain ⟨b,bδ,rfl⟩ := (ef δ b).mp ((moved h.function).output_mem_of_pairMember jb)
      have eq := fg.symm_l.trans_l base (fn0_of_function_l ke ((space f).mp fA)) fj
      exact congrArg e (((h.read g j a b ((entry g a q).mpr ga) ((entry j b q).mpr jb)).1).mpr
        ((eq_read g j).mpr eq)))
    (fun f a _ fa => (fa |> (sat f a).mp).elim fun _ row => (moved h.function).output_mem_of_pairMember row.2.1)
  have old {g a} (ga : Rd_entry_d g a q) : Rd_entry_d (e g) (e a) q' := by
    have gA := h.function.input_mem_of_pairMember ga
    have fn := moved ((h.space g).mp gA)
    exact (law (e g) (e a)).mpr ⟨(space (e g)).mpr fn,(sat (e g) (e a)).mpr
      ⟨e g,mem.mpr gA,(entry g a q).mp ga,rp_eq_refl_l base (fn0_of_function_l ke fn)⟩⟩
  have from_row {f a} (fa : Rd_entry_d f a q') :
      ∃ g b, Rd_entry_d g b q ∧ e b = a ∧ Rp_eq_d (e θ) V f (e g) := by
    obtain_dep ⟨g,gA,ga,eq⟩ := (sat f a).mp ((law f a).mp fa).2
    obtain ⟨g,gA,rfl⟩ := (ef A g).mp gA
    obtain ⟨b,bδ,rfl⟩ := (ef δ a).mp ((moved h.function).output_mem_of_pairMember ga)
    exact ⟨g,b,(entry g b q).mpr ga,rfl,eq⟩
  obtain_dep ⟨S,_,rel⟩ := wf_membership_l ZE (e θ)
  have point g f : Rp_rel_d J (e θ) V S g f ↔
      ∃ C, XE.mem C V ∧ ∀ i, XE.mem i C → Rq_point_d (e θ) g f i := by
    refine exists_congr fun C => and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun _ => ?_
    refine exists_congr fun a => and_congr_right fun aθ => exists_congr fun b => and_congr_right fun bθ => ?_
    exact and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun h => ((rel a b).mp h).2.2,fun h => (rel a b).mpr ⟨aθ,bθ,h⟩⟩
  refine_pack ⟨V,A',q',v,comp,basis,⟨space,oq,qf,?_,?_⟩,fun g a => ⟨old,?_⟩⟩
  · intro a aδ
    obtain ⟨a,aδ₀,rfl⟩ := (ef δ a).mp aδ
    obtain_dep ⟨g,gA,ga⟩ := h.onto a aδ₀
    exact ⟨e g,(space (e g)).mpr (moved ((h.space g).mp gA)),old ga⟩
  · intro f g a b fa gb
    obtain_dep ⟨f₀,a₀,fa₀,rfl,ef₀⟩ := from_row fa
    obtain_dep ⟨g₀,b₀,gb₀,rfl,eg₀⟩ := from_row gb
    have ff := fn0_of_function_l ke ((space f).mp (qf.input_mem_of_pairMember fa))
    have gg := fn0_of_function_l ke ((space g).mp (qf.input_mem_of_pairMember gb))
    have ff₀ := fn0_of_function_l ke (moved ((h.space f₀).mp (h.function.input_mem_of_pairMember fa₀)))
    have gg₀ := fn0_of_function_l ke (moved ((h.space g₀).mp (h.function.input_mem_of_pairMember gb₀)))
    have eq : Rp_eq_d (e θ) V (e f₀) (e g₀) ↔ Rp_eq_d (e θ) V f g :=
      ⟨fun p => (ef₀.trans_l base ff₀ p).trans_l base gg₀ eg₀.symm_l,
        fun p => (ef₀.symm_l.trans_l base ff p).trans_l base gg eg₀⟩
    have order := rp_rel_congr_l J (R := S) base ff gg ff₀ gg₀ ef₀ eg₀
    have prev := h.read f₀ g₀ a₀ b₀ fa₀ gb₀
    exact ⟨(show e a₀ = e b₀ ↔ a₀ = b₀ from ⟨fun h => ei h,congrArg e⟩).trans
        (prev.1.trans ((eq_read f₀ g₀).trans eq)),
      mem.trans (prev.2.trans ((lt_read f₀ g₀).trans
        ((point (e f₀) (e g₀)).symm.trans (order.symm.trans (point f g)))))⟩
  · intro ga
    have gf := (space (e g)).mp (qf.input_mem_of_pairMember ga)
    let ξ : Env M 3 := ⟨fun i => [D,θ,g].get i,fun _ => g⟩
    have tr := delta0_image_l e ei ef (fn0_delta_l (.bound 0 : Term 3) (.bound 1) (.bound 2)) ξ
    have gf₀ : Fn0_d D θ g := (fn0_sat_l Z.1 ξ ..).mp
      (tr.mpr ((fn0_sat_l ZE.1 (image_env_l e ξ) ..).mpr (fn0_of_function_l ke gf)))
    obtain_dep ⟨a₀,_,ga₀⟩ := h.function.2.2 g ((h.space g).mpr (fn0_function_l kp gf₀))
    exact ei (qf.1.2 (e g) (e a₀) (e a) (old ga₀) ga) ▸ ga₀

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_MeasureForcingQuotient

section _merged_1_MeasureForcingProjection
/-! # 小强迫保持原坐标投影和规范序数比较 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (Z : M.Models ZF) (ZN : N.Models ZF)
variable (e : M.Domain → N.Domain) (ei : Function.Injective e)
variable (ef : ∀ a x, N.mem x (e a) ↔ ∃ d, M.mem d a ∧ e d = x)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)

include ei ef in
/-- 由原测度一集生成的提升在每个旧集合上给出原判定。 -/
theorem rq_basis_image_mem_l {X U B : M.Domain} {U' : N.Domain}
    (u : FilterZF.IsFilter_d (ℳ := M) X U)
    (base : ∀ C, N.mem C U' ↔ N.MemberSubset C (e X) ∧ ∃ A, M.mem A U ∧ N.MemberSubset (e A) C) :
    M.mem B U ↔ N.mem (e B) U' := by
  refine ⟨fun bU => (base (e B)).mpr ⟨(image_subset_iff_l e ei ef).mpr (u.1 B bU),B,bU,fun _ h => h⟩,?_⟩
  intro bU
  obtain_dep ⟨sub,A,aU,ab⟩ := (base (e B)).mp bU
  exact u.2.2.1 A B aU ((image_subset_iff_l e ei ef).mp ab) ((image_subset_iff_l e ei ef).mp sub)

include Z ZN ei ef in
/-- 原坐标图上的实际逆像逐点保持。 -/
theorem rq_pull_image_l {X t A C : M.Domain} (pull : FilterZF.Pull_d X t A C) :
    FilterZF.Pull_d (e X) (e t) (e A) (e C) := by
  have edge i a := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) ZN.1 i a t
  intro x
  constructor
  · intro xc
    obtain ⟨i,ic,rfl⟩ := (ef C x).mp xc
    obtain_dep ⟨ix,a,aa,ia⟩ := (pull i).mp ic
    exact ⟨(image_member_l e ei ef).mpr ix,e a,(image_member_l e ei ef).mpr aa,(edge i a).mp ia⟩
  · rintro ⟨xx,a,aa,xa⟩
    obtain ⟨i,ix,rfl⟩ := (ef X x).mp xx
    obtain ⟨a₀,aa₀,rfl⟩ := (ef A a).mp aa
    exact (image_member_l e ei ef).mpr ((pull i).mpr ⟨ix,a₀,aa₀,(edge i a₀).mpr xa⟩)

include Z ZN ei ef in
/-- 两个由地面测度一集生成的提升沿同一原坐标图协调。 -/
theorem rq_push_image_l {X Y U V t : M.Domain} {U' V' : N.Domain}
    (ft : Fn0_d X Y t) (push : Ed_push_d X Y U t V)
    (u : FilterZF.Maximal_d (ℳ := N) (e X) U') (v : FilterZF.Maximal_d (ℳ := N) (e Y) V')
    (ub : ∀ B, N.mem B U' ↔ N.MemberSubset B (e X) ∧ ∃ A, M.mem A U ∧ N.MemberSubset (e A) B)
    (vb : ∀ B, N.mem B V' ↔ N.MemberSubset B (e Y) ∧ ∃ A, M.mem A V ∧ N.MemberSubset (e A) B) :
    Ed_push_d (e X) (e Y) U' (e t) V' := by
  let kp := ZF.modelsKP Z
  let kn := ZF.modelsKP ZN
  have f := image_function_l (hEN := ZN.1) (hPN := KP.exists_pair kn) e ei ef (fn0_function_l kp ft)
  obtain_dep ⟨W,h,w⟩ := ed_push_measure_l ZN u (fn0_of_function_l kn f)
  have incl : N.MemberSubset V' W := by
    intro B bV
    obtain_dep ⟨by₀,A,aV,ab⟩ := (vb B).mp bV
    obtain_dep ⟨ax,C,cU,pull⟩ := (push A).mp aV
    have image := rq_pull_image_l Z ZN e ei ef pull
    have cx := (image_subset_iff_l e ei ef).mpr (fun x hx => ((pull x).mp hx).1)
    have cu := (ub (e C)).mpr ⟨cx,C,cU,fun _ h => h⟩
    have aw := (h (e A)).mpr ⟨(image_subset_iff_l e ei ef).mpr ax,e C,cu,image⟩
    exact w.1.2.2.1 (e A) B aw ab by₀
  have back := v.2.2 W w.1 w.2.1 incl
  exact (ZN.1.eq_of_same_members W V' (fun A => ⟨back A,incl A⟩)) ▸ h

include Z ZN ei ef in
/-- 旧载体的前缀协调也能从提升后的协调检验反射回地面。 -/
theorem rq_push_reflect_l {X Y U V t : M.Domain} {U' V' : N.Domain}
    (u : FilterZF.IsFilter_d (ℳ := M) X U) (v : FilterZF.IsFilter_d (ℳ := M) Y V)
    (ub : ∀ B, N.mem B U' ↔ N.MemberSubset B (e X) ∧ ∃ A, M.mem A U ∧ N.MemberSubset (e A) B)
    (vb : ∀ B, N.mem B V' ↔ N.MemberSubset B (e Y) ∧ ∃ A, M.mem A V ∧ N.MemberSubset (e A) B)
    (push : Ed_push_d (e X) (e Y) U' (e t) V') :
    Ed_push_d X Y U t V := by
  intro A
  constructor
  · intro av
    have ay := v.1 A av
    obtain_dep ⟨C,pull⟩ := ed_pull_l Z X t A
    have c := (push.member_l ZN.1 ((image_subset_iff_l e ei ef).mpr ay)
      (rq_pull_image_l Z ZN e ei ef pull)).mp ((rq_basis_image_mem_l e ei ef v vb).mp av)
    exact ⟨ay,C,(rq_basis_image_mem_l e ei ef u ub).mpr c,pull⟩
  · rintro ⟨ay,C,cu,pull⟩
    have av := (push (e A)).mpr ⟨(image_subset_iff_l e ei ef).mpr ay,e C,
      (rq_basis_image_mem_l e ei ef u ub).mp cu,rq_pull_image_l Z ZN e ei ef pull⟩
    exact (rq_basis_image_mem_l e ei ef v vb).mpr av

include ei ef in
/-- 在规范提升商里，沿原坐标逆像求出的序数仍是同一个地面序数。 -/
theorem rq_lift_value_image_l {X Y θ U V t A B α β q r : M.Domain}
    {U' V' A' B' q' r' : N.Domain}
    (ft : Fn0_d X Y t) (push : Ed_push_d X Y U t V)
    (p : Rq_ordinal_quotient_d Z Y θ V A α q) (p' : Rq_ordinal_quotient_d Z X θ U B β r)
    (q₀ : Rq_ordinal_quotient_d ZN (e Y) (e θ) V' A' (e α) q')
    (r₀ : Rq_ordinal_quotient_d ZN (e X) (e θ) U' B' (e β) r')
    (u : FilterZF.IsFilter_d (ℳ := M) X U) (v : FilterZF.IsFilter_d (ℳ := M) Y V)
    (u' : FilterZF.IsFilter_d (ℳ := N) (e X) U') (v' : FilterZF.IsFilter_d (ℳ := N) (e Y) V')
    (push' : Ed_push_d (e X) (e Y) U' (e t) V')
    (qr : ∀ f a, Rd_entry_d f a q → Rd_entry_d (e f) (e a) q')
    (rr : ∀ g b, Rd_entry_d g b r → Rd_entry_d (e g) (e b) r')
    (a b : M.Domain) :
    Rq_lift_value_d X Y θ t q r a b ↔
      Rq_lift_value_d (e X) (e Y) (e θ) (e t) q' r' (e a) (e b) := by
  let kp := ZF.modelsKP Z
  let kn := ZF.modelsKP ZN
  have tf := fn0_of_function_l kn
    (image_function_l (hEN := ZN.1) (hPN := KP.exists_pair kn) e ei ef (fn0_function_l kp ft))
  have up {a b} (ab : Rq_lift_value_d X Y θ t q r a b) :
      Rq_lift_value_d (e X) (e Y) (e θ) (e t) q' r' (e a) (e b) := by
    obtain_dep ⟨f,g,fa,gb,cp⟩ := ab
    let ξ : Env M 6 := ⟨fun i => [X,Y,θ,t,f,g].get i,fun _ => t⟩
    have tr := delta0_image_l e ei ef (cp0_delta_l (.bound 0 : Term 6) (.bound 1)
      (.bound 2) (.bound 3) (.bound 4) (.bound 5)) ξ
    exact ⟨e f,e g,qr f a fa,rr g b gb,(cp0_sat_l ZN.1 (image_env_l e ξ) ..).mp
      (tr.mp ((cp0_sat_l Z.1 ξ ..).mpr cp))⟩
  refine ⟨up,fun ab => ?_⟩
  obtain_dep ⟨j,ji,law,_⟩ := p.project_l Z p' v u push ft
  obtain_dep ⟨k,ki,law',_⟩ := q₀.project_l ZN r₀ v' u' push' tf
  obtain_dep ⟨f,g,fa,gb,cp⟩ := ab
  have aα := (image_member_l e ei ef).mp (q₀.function.output_mem_of_pairMember fa)
  obtain_dep ⟨c,_,ac⟩ := ji.1.2.2 a aα
  have eq := ei (ki.1.1.2 (e a) (e c) (e b)
    ((law' (e a) (e c)).mpr (up ((law a c).mp ac)))
    ((law' (e a) (e b)).mpr ⟨f,g,fa,gb,cp⟩))
  exact (law a b).mp (eq ▸ ac)

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_MeasureForcingProjection
