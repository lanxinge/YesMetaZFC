import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingQuotient

/-! # 小强迫保持原坐标投影和规范序数比较 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (Z : M.Models ZF) (ZN : N.Models ZF)
variable (e : M.Domain → N.Domain) (ei : Function.Injective e)
variable (ef : ∀ a x, N.mem x (e a) ↔ ∃ d, M.mem d a ∧ e d = x)
local notation "I" => kp_pair_l (ZF.modelsKP Z)
local notation "J" => kp_pair_l (ZF.modelsKP ZN)

include ei ef in
/-- 由原测度一集生成的提升在每个旧集合上给出原判定。 -/
theorem rq_basis_image_mem_l {X U B : M.Domain} {U' : N.Domain}
    (u : FilterZF.IsFilter_d (ℳ := M) X U)
    (base : ∀ C, N.mem C U' ↔ N.MemberSubset C (e X) ∧ ∃ A, M.mem A U ∧ N.MemberSubset (e A) C) :
    M.mem B U ↔ N.mem (e B) U' := by
  refine ⟨fun bU => (base (e B)).mpr ⟨(image_subset_iff_l e ei ef).mpr (u.1 B bU),B,bU,fun _ h => h⟩,?_⟩
  intro bU
  obtain ⟨sub,A,aU,ab⟩ := (base (e B)).mp bU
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
    obtain ⟨ix,a,aa,ia⟩ := (pull i).mp ic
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
  obtain ⟨W,h,w⟩ := ed_push_measure_l ZN u (fn0_of_function_l kn f)
  have incl : N.MemberSubset V' W := by
    intro B bV
    obtain ⟨by₀,A,aV,ab⟩ := (vb B).mp bV
    obtain ⟨ax,C,cU,pull⟩ := (push A).mp aV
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
    obtain ⟨C,pull⟩ := ed_pull_l Z X t A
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
    obtain ⟨f,g,fa,gb,cp⟩ := ab
    let ξ : Env M 6 := ⟨fun i => [X,Y,θ,t,f,g].get i,fun _ => t⟩
    have tr := delta0_image_l e ei ef (cp0_delta_l (.bound 0 : Term 6) (.bound 1)
      (.bound 2) (.bound 3) (.bound 4) (.bound 5)) ξ
    exact ⟨e f,e g,qr f a fa,rr g b gb,(cp0_sat_l ZN.1 (image_env_l e ξ) ..).mp
      (tr.mp ((cp0_sat_l Z.1 ξ ..).mpr cp))⟩
  refine ⟨up,fun ab => ?_⟩
  obtain ⟨j,ji,law,_⟩ := p.project_l Z p' v u push ft
  obtain ⟨k,ki,law',_⟩ := q₀.project_l ZN r₀ v' u' push' tf
  obtain ⟨f,g,fa,gb,cp⟩ := ab
  have aα := (image_member_l e ei ef).mp (q₀.function.output_mem_of_pairMember fa)
  obtain ⟨c,_,ac⟩ := ji.1.2.2 a aα
  have eq := ei (ki.1.1.2 (e a) (e c) (e b)
    ((law' (e a) (e c)).mpr (up ((law a c).mp ac)))
    ((law' (e a) (e b)).mpr ⟨f,g,fa,gb,cp⟩))
  exact (law a b).mp (eq ▸ ac)

end YesMetaZFC.SetTheory.LargeCardinal
