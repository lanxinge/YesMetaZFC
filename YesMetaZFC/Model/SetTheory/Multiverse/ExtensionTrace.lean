import YesMetaZFC.Model.SetTheory.Multiverse.SetForcingClosure
import YesMetaZFC.Model.SetTheory.Internal.FiniteSubsetImage

/-! # 传递嵌入两端的标准系统

标准迹只看外部标准数码。非标准 ω 中，一次内部有限截断即可回拉全部标准位。
另外给出带任意指定参数的完整型在地面的有限实现判准。
-/
namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project Internal FirstOrderSemantics Model.Forcing.Internal
universe u v

section
variable {M : Structure.{u}} {N : Structure.{v}}
  (Z : M.Models ZF) (W : N.Models ZF) (e : M.Domain → N.Domain)
  (ei : Function.Injective e) (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
  {ω : M.Domain} (hw : M.IsOmega ω)

include Z W ei full in
private theoremₛ ssy_trace_l (a : M.Domain) (n : Nat) :
    Mv_trace_d a n ↔ Mv_trace_d (e a) n := by
  obtain ⟨i, hi⟩ := num_exists_l (ZF.modelsKP Z) n
  have ie := image_num_l e ei full Z.1 W.1 hi
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨e x,image_num_l e ei full Z.1 W.1 hx,(image_member_l e ei full).mpr h⟩
  · rintro ⟨x,hx,h⟩
    rw [num_unique_l W.1 hx ie] at h
    exact ⟨i,hi,(image_member_l e ei full).mp h⟩

include Z W ei full hw in
/-- 用一个非标准截止点一次取回全体标准位。 -/
theoremₛ ssy_image_l (ns : ¬ Omega_std_d ω) (P : Nat → Prop) :
    Mv_ssy_d M P ↔ Mv_ssy_d N P := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨e a,fun n => (ssy_trace_l Z W e ei full a n).symm.trans (ha n)⟩
  · rintro ⟨a,ha⟩
    have ow := image_omega_kp_l e ei full Z (ZF.modelsKP W) hw
    obtain ⟨⟨b,bw⟩,bn⟩ := omega_nonstd_l ns
    let eb := e b
    letₛ D := ⟪x ∈ eb | x ∈ a⟫ via W
    obtain ⟨c,_,hc⟩ := image_finite_subset_pull_l Z W e ei full hw ow bw
      (B := D) (fun x h => ((hD x).mp h).1)
    refine ⟨c,fun n => (ssy_trace_l Z W e ei full c n).trans (Iff.trans ?_ (ha n))⟩
    rw [hc]
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨x,hx,((hD x).mp h).2⟩
    · rintro ⟨x,hx,h⟩
      obtain ⟨i,hi⟩ := num_exists_l (ZF.modelsKP Z) n
      have hb := ns_above_l (ZF.modelsKP Z) hw bw bn (y := i) ⟨n,hi⟩
      rw [num_unique_l W.1 hx (image_num_l e ei full Z.1 W.1 hi)] at h
      exact ⟨e i,image_num_l e ei full Z.1 W.1 hi,(hD _).mpr ⟨(image_member_l e ei full).mpr hb,h⟩⟩

include Z W ei full hw in
/-- 标准系统一致的确切条件。右侧第二项是内部 ω 的子集全部在旧像中。 -/
theoremₛ ssy_exact_l :
    (∀ P, Mv_ssy_d M P ↔ Mv_ssy_d N P) ↔
    (¬ Omega_std_d ω) ∨
      ∀ a, N.MemberSubset a (e ω) → ∃ c, M.MemberSubset c ω ∧ e c = a := by
  constructor
  · intro ss
    by_cases std : Omega_std_d ω
    · right
      intro a sub
      obtain ⟨b,hb⟩ := (ss (Mv_trace_d a)).mpr ⟨a,fun _ => Iff.rfl⟩
      letₛ c := ⟪x ∈ ω | x ∈ b⟫ via Z
      refine ⟨c,fun x h => ((hc x).mp h).1, W.1.eq_of_same_members _ _ (fun y => ?_)⟩
      constructor
      · intro hy
        obtain ⟨x,xc,rfl⟩ := (full c y).mp hy
        obtain ⟨xw,xb⟩ := (hc _).mp xc
        obtain ⟨n,hx⟩ := std x xw
        obtain ⟨v,hv,va⟩ := (hb n).mp ⟨x,hx,xb⟩
        exact (num_unique_l W.1 hv (image_num_l e ei full Z.1 W.1 hx)) ▸ va
      · intro hy
        obtain ⟨x,xw,rfl⟩ := (full ω y).mp (sub _ hy)
        obtain ⟨n,hx⟩ := std x xw
        obtain ⟨v,hv,vb⟩ := (hb n).mpr ⟨e x,image_num_l e ei full Z.1 W.1 hx,hy⟩
        exact (full _ _).mpr ⟨x,(hc _).mpr ⟨xw,num_unique_l Z.1 hv hx ▸ vb⟩,rfl⟩
    · exact Or.inl std
  · rintro (ns | noNew)
    · exact ssy_image_l Z W e ei full hw ns
    · intro P
      constructor
      · rintro ⟨b,hb⟩
        exact ⟨e b,fun n => (ssy_trace_l Z W e ei full b n).symm.trans (hb n)⟩
      · rintro ⟨a,ha⟩
        let ew := e ω
        letₛ D := ⟪x ∈ ew | x ∈ a⟫ via W
        obtain ⟨c,_,eq⟩ := noNew D (fun x h => ((hD _).mp h).1)
        have ow := image_omega_kp_l e ei full Z (ZF.modelsKP W) hw
        refine ⟨c,fun n => (ssy_trace_l Z W e ei full c n).trans (Iff.trans ?_ (ha n))⟩
        rw [eq]
        exact ⟨fun ⟨x,nx,h⟩ => ⟨x,nx,((hD _).mp h).2⟩,
          fun ⟨x,nx,h⟩ => ⟨x,nx,(hD _).mpr ⟨num_mem_l W.1 ow nx,h⟩⟩⟩
end

/-- 不要求扩张满足饱和性，对任意已有的泛滤成立。 -/
theoremₛ ssy_forcing_l {M : Structure.{u}} (Z : M.Models ZF) {ω : M.Domain}
    (hw : M.IsOmega ω) (ns : ¬ Omega_std_d ω)
    {B R z : M.Domain} (O : Cond_order_d M B R z) {U} (G : Generic_d M B R z U) :
    ∀ S, Mv_ssy_d M S ↔ Mv_ssy_d (extension_l M Z B R z U) S := by
  obtain ⟨b,hb⟩ := G.inhabited
  obtain ⟨e,_,full,inj⟩ := check_map_l O Z G hb
  exact ssy_image_l Z (preserves_zf_l O Z G) e inj full hw ns

section
open Logic.FirstOrder
attribute [local implicit_reducible] SetTheory.signature

/-- 对任意预先对应的有限参数，若目标完整型已有地面迹码，
在地面找到同型对象等价于每一份外部有限测试有解。参数不预设初等一致。 -/
theoremₛ gh_reflect_iff_l {M : SetTheory.Structure.{u}} {N : SetTheory.Structure.{v}}
    (K : M.Models KP) {ω : M.Domain} (hw : M.IsOmega ω)
    (sat : Mv_saturated_d (FirstOrderSemantics.model_l M)) {Δ : SortContext ℒ}
    (a : Logic.FirstOrder.Env (FirstOrderSemantics.model_l M) [] Δ)
    (b : Logic.FirstOrder.Env (FirstOrderSemantics.model_l N) [] Δ) (x : N.Domain)
    (code : Mv_ssy_d M (Mv_type_d (b.pushFree (sort := SetSort.set) x))) :
    (∃ y : M.Domain, Gh_agree_d (b.pushFree (sort := SetSort.set) x) (a.pushFree y)) ↔
      ∀ l : List (OpenFormula ℒ (SetSort.set :: Δ)), (∀ φ ∈ l, φ.satisfies (b.pushFree x)) →
        ∃ y : M.Domain, ∀ φ ∈ l, φ.satisfies (a.pushFree y) := by
  constructor
  · rintro ⟨y,agree⟩ l h
    exact ⟨y,fun φ mem => (agree φ).mp (h φ mem)⟩
  · intro finite
    obtain ⟨y,realize⟩ := gh_ssy_realize_l K hw sat a (fun φ => φ.satisfies (b.pushFree x)) code finite
    refine ⟨y,fun φ => ⟨realize φ,?_⟩⟩
    intro hy
    exact Classical.byContradiction fun h => realize (.neg φ) h hy
end

end YesMetaZFC.SetTheory.Multiverse
