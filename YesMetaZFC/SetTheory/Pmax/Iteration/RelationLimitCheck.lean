import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryInput
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModelCheck

/-! # 原极限生成的有界检验 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) in
set_predicate Il_limit_cover0_d / il_limit_cover0_m (i y G) in M using hE :=
  ⟪∃ k ∈ i, ∃ e ∈ G, ∃ p ∈ e, ∃ r ∈ p, kpair0_sat_l(r,k,i) ∧
    ∃ q ∈ e, ∃ f ∈ q, kpair0_sat_l(e,r,f) ∧
    ∃ a ∈ f, ∃ s ∈ a, ∃ x ∈ s, kpair0_sat_l(a,x,y)⟫

theorem il_limit_cover0_delta_l {n} (i y G : Term n) : (il_limit_cover0_m i y G).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _
      (.conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))))))))))

/-- 旧腿的值在原箭头表上读取。配对的两个坐标都落在该配对的二重成员界内。 -/
theorem il_limit_cover0_iff_l {i y G : M.Domain} :
    Il_limit_cover0_d i y G ↔ ∃ k, M.mem k i ∧ ∃ f x, It_map_d G k i f ∧ Rd_entry_d x y f := by
  constructor
  · rintro ⟨k,ki,e,eG,p,_,r,_,kr,q,_,f,_,rfe,a,af,s,_,x,_,axy⟩
    exact ⟨k,ki,f,x,⟨r,kr,e,rfe,eG⟩,⟨a,axy,af⟩⟩
  · rintro ⟨k,ki,f,x,⟨r,kr,e,rfe,eG⟩,⟨a,axy,af⟩⟩
    obtain ⟨p,pe,rp⟩ := (kpair_union_l M rfe r).mpr (.inl rfl)
    obtain ⟨q,qe,fq⟩ := (kpair_union_l M rfe f).mpr (.inr rfl)
    obtain ⟨s,sa,xs⟩ := (kpair_union_l M axy x).mpr (.inl rfl)
    exact ⟨k,ki,e,eG,p,pe,r,rp,kr,q,qe,f,fq,rfe,a,af,s,sa,x,xs,axy⟩

variable (hE : Extensional M) (kp : M.Models KP) in
set_predicate Il_input_limits0_d / il_input_limits0_m (α Q G) in M using hE, kp :=
  ⟪∀ i ∈ α, KP.limit0_sat_l(i) →
    ∀ e ∈ Q, ∀ r ∈ e, ∀ a ∈ r, kpair0_sat_l(e,i,a) →
      ∀ p ∈ a, ∀ B ∈ p, ∀ s ∈ a, ∀ V ∈ s, Smdl0_d(a,B,V) →
      ∀ y ∈ B, Il_limit_cover0_d(i,y,G)⟫

theorem il_input_limits0_delta_l {n} (α Q G : Term n) : (il_input_limits0_m α Q G).IsDelta0 := by
  refine .forallMem _ (.imp (KP.limit0_delta_l ..) ?_)
  refine .forallMem _ (.forallMem _ (.forallMem _ (.imp (kpair0_delta_l ..) ?_)))
  exact .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (smdl0_delta_l ..) (.forallMem _ (il_limit_cover0_delta_l ..))))))

/-- 由原极限条目读出任意末元素的实际旧腿代表。原关系行只需 KP。 -/
theorem Il_input_limits0_d.read_l (kp : M.Models KP) {α Q G i a B V y : M.Domain}
    (h : Il_input_limits0_d α Q G) (ia : M.mem i α) (li : M.IsLimitOrdinal i)
    (iq : Rd_entry_d i a Q) (ma : Smdl_d (kp_pair_l kp) a B V) (hy : M.mem y B) :
    ∃ k, M.mem k i ∧ ∃ f x, It_map_d G k i f ∧ Rd_entry_d x y f := by
  obtain ⟨e,ei,eQ⟩ := iq
  obtain ⟨r,re,ar⟩ := (kpair_union_l M ei a).mpr (.inr rfl)
  obtain ⟨p,pa,Bp⟩ := (kpair_union_l M ma.1 B).mpr (.inl rfl)
  obtain ⟨s,sa,Vs⟩ := (kpair_union_l M ma.1 V).mpr (.inr rfl)
  exact il_limit_cover0_iff_l.mp (h i ia li e eQ r re a ar ei p pa B Bp s sa V Vs
    ((smdl0_iff_l kp).mpr ma) y hy)

variable (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z

/-- 同一模型表、同一过渡图上的有界检验精确给出原极限覆盖。 -/
theorem il_input_limits0_iff_l {α Q G : M.Domain} :
    Il_input_limits0_d α Q G ↔ Il_input_limits_d Z α Q G := by
  constructor
  · exact fun h _ _ _ _ ia li iq ma _ hy => h.read_l kp ia li iq ma hy
  · intro h i ia li e eQ r re a ar ei p pa B Bp s sa V Vs ma y hy
    exact il_limit_cover0_iff_l.mpr (h i a B V ia li ⟨e,ei,eQ⟩ ((smdl0_iff_l kp).mp ma) y hy)

end YesMetaZFC.SetTheory.Pmax
