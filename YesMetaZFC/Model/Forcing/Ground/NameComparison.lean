import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph

/-! # 满成员地嵌入上的名字支撑及实际取值 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u v w
variable {M : Structure.{u}} {N : Structure.{v}}

/-- 旧支撑整体可沿满成员嵌入读取，包含每个内部子名与它的系数。 -/
theorem image_supp_l (ZM : M.Models KP) (ZN : Extensional N)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {Q S : M.Domain} : Supp_d M Q S ↔ Supp_d N (e Q) (e S) := by
  constructor
  · intro h t ht p hp
    obtain ⟨t,ts,rfl⟩ := (ef S t).mp ht
    obtain ⟨p,pt,rfl⟩ := (ef t p).mp hp
    obtain_dep ⟨a,b,pair,ha,hb⟩ := h t ts p pt
    exact ⟨e a,e b,image_kpair_l e ef pair,(image_member_l e ei ef).mpr ha,(image_member_l e ei ef).mpr hb⟩
  · intro h t ht p hp
    obtain_dep ⟨a,b,pair,ha,hb⟩ := h (e t) ((image_member_l e ei ef).mpr ht)
      (e p) ((image_member_l e ei ef).mpr hp)
    obtain ⟨a,as,rfl⟩ := (ef S a).mp ha
    obtain ⟨b,bq,rfl⟩ := (ef Q b).mp hb
    obtain ⟨q,hq⟩ := (kp_pair_l ZM).total a b
    have eq := ei (kpair_unique_l N ZN (image_kpair_l e ef hq) pair)
    exact ⟨a,b,eq ▸ hq,as,bq⟩

/-- 两个实际商若各自在共同背景中成员满，而且使用同一滤子，便在旧名字上逐点相等。
    递归用旧名字的可达性，每个决定成员的实际子名字都从共同系数读回。 -/
theorem image_qval_agree_l {D : Structure.{w}} (hD : Extensional D)
    (ZM : M.Models ZF) (ZN : N.Models ZF)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {Q R z : M.Domain} (O : Cond_order_d M Q R z) (O' : Cond_order_d N (e Q) (e R) (e z))
    {G : M.Domain → Prop} {H : N.Domain → Prop} (g : Generic_d M Q R z G)
    (h : Generic_d N (e Q) (e R) (e z) H) (same : ∀ p, G p ↔ H (e p))
    (j : (extension_l M ZM Q R z G).Domain → D.Domain)
    (k : (extension_l N ZN (e Q) (e R) (e z) H).Domain → D.Domain)
    (jf : ∀ a y, D.mem y (j a) ↔ ∃ x, (extension_l M ZM Q R z G).mem x a ∧ j x = y)
    (kf : ∀ a y, D.mem y (k a) ↔ ∃ x, (extension_l N ZN (e Q) (e R) (e z) H).mem x a ∧ k x = y)
    {t : M.Domain} (acc : Acc M.mem t) :
    ∀ x y, Qval_d M Q R z G t x → Qval_d N (e Q) (e R) (e z) H (e t) y → j x = k y := by
  have step (t : M.Domain) (a : Acc (Relation.TransGen M.mem) t) :
      ∀ x y, Qval_d M Q R z G t x → Qval_d N (e Q) (e R) (e z) H (e t) y → j x = k y := by
    induction a with
    | intro t _ ih =>
      intro x y tx ty
      have sub {s p} (e₀ : Entry_d M s p t) := ih s (entry_descent_l M e₀)
      have entry s p := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP ZM)) ZN.1 s p t
      apply hD.eq_of_same_members
      intro v
      rw [jf,kf]
      constructor
      · rintro ⟨u,ux,rfl⟩
        obtain_dep ⟨s,p,sp,gp,su⟩ := (qval_mem_l O ZM g tx).mp ux
        have es := (entry s p).mp sp
        obtain ⟨w,sw⟩ := name_value_l (R := e R) (z := e z) (U := H)
          (name_entry_l N (qval_name_l ty) es).1
        exact ⟨w,(qval_mem_l O' ZN h ty).mpr ⟨e s,e p,es,(same p).mp gp,sw⟩,(sub sp u w su sw).symm⟩
      · rintro ⟨w,wy,rfl⟩
        obtain_dep ⟨s,p,sp,hp,sw⟩ := (qval_mem_l O' ZN h ty).mp wy
        have graph q (hq : M.mem q t) : ∃ s p, KPair_d M q s p := by
          obtain_dep ⟨S,tS,hS⟩ := qval_name_l tx
          obtain_dep ⟨s,p,pair,_,_⟩ := hS t tS q hq
          exact ⟨s,p,pair⟩
        obtain_dep ⟨s,p,hsp,rfl,rfl⟩ := (image_entries_l e ef graph s p).mp sp
        obtain ⟨u,su⟩ := name_value_l (R := R) (z := z) (U := G) (name_entry_l M (qval_name_l tx) hsp).1
        exact ⟨u,(qval_mem_l O ZM g tx).mpr ⟨s,p,hsp,(same p).mpr hp,su⟩,sub hsp u w su sw⟩
  exact step t acc.transGen

end YesMetaZFC.Model.Forcing.Internal
