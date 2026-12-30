import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSingleHull

/-! # 沿一张固定图提升见证壳并回收坍塌 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e d f g P x a b r A V h H D F p : M.Domain}
variable {u α E B J L Q T U G C q y : M.Domain}
variable {O N K₀ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (l : M.Models KP) in
/-- 从大壳的坍塌取回小壳的坍塌。要求在每个非空的 Jensen 层内可取回，
以便同时用于首变的前驱和临界点处新拼回的后继。 -/
set_predicate Rwc_carry_d / rwc_carry_m (H B J E) in M using l,l.1 :=
  ⟪∀ Y C F, Rwc_iso_d(H,B,Y,C,F) → ∃ V P G, Rwc_iso_d(J,E,V,P,G) ∧
    ∀ A α T, KP.ord0_sat_l(α) → Ja_value_d(A,α,T) → Y ∈ T → C ∈ T → V ∈ T ∧ P ∈ T⟫

variable (l : M.Models KP) in
/-- 在小载体 Y 上取壳 J，从固定的图 g 读出大载体 X 上的壳 H。
H 在 Y 上的截面恰为 J。可预先指定任一高参数。 -/
set_predicate Rwc_transfer_d / rwc_transfer_m (ω O X B c Y E e g) in M using l,l.1 :=
  ⟪Y ⊆ X ∧ ∀ p ∈ X, ∃ q ∈ Y, ∀ J, Rw_hull_d(ω,e,Y,J) → q ∈ J →
    ∃ H, Rw_hull_d(ω,c,X,H) ∧ p ∈ H ∧ (∀ x ∈ Y, x ∈ H ↔ x ∈ J) ∧
      (∀ x ∈ X, x ∈ H ↔ ∃ y ∈ J, rd_entry0_sat_l(y,x,g)) ∧ Rwc_carry_d(H,B,J,E) ∧
      (Rwc_good_d(O,X,B,H) → Rwc_good_d(O,Y,E,J))⟫

theoremₛ Rwc_carry_d.trans_l (a : Rwc_carry_d H B J E)
    (b : Rwc_carry_d J E K₀ D) : Rwc_carry_d H B K₀ D := by
  intro Y C F iso
  haveₛ⟨V,P,G,img,read⟩ := a Y C F iso
  haveₛ⟨U,L,Q,small,get⟩ := b V P G img
  refine ⟨U,L,Q,small,?_⟩
  intro A α T o lt yt ct
  have ⟨vt,pt⟩ := read A α T o lt yt ct
  exact get A α T o lt vt pt

theoremₛ Rwc_transfer_d.cond_l {l : M.Models KP}
    (lift : Rwc_transfer_d l ω O X B c Y E e g)
    (px : M.mem p X) (cond : Rw_cond_d l ω O N X B c p) :
    ∃ q, M.mem q Y ∧ Rw_cond_d l ω O N Y E e q := by
  haveₛ⟨q,qy,up⟩ := lift.2 _ px
  refine ⟨q,qy,?_⟩
  intro J h nj qj
  haveₛ⟨H,high,ph,trace,_,_,good⟩ := up _ h qj
  exact good (cond H high (fun x xn => (trace x (h.1 _ (nj _ xn))).mpr (nj _ xn)) ph)

include Z

theoremₛ Rwc_extension_d.transfer_l (ext : Rwc_extension_d k ω U X B c E e) :
    ∃ g, Rwc_transfer_d k ω U X B c X E e g := by
  obtainₛ g,rel,edge := ⟪x,y ∈ X | x = y⟫ using I
  refine ⟨g,(fun _ h => h),fun p px => ⟨p,px,?_⟩⟩
  intro J h pj
  have ⟨orig,good,carry⟩ := ext J h
  refine ⟨J,orig,pj,(fun _ _ => Iff.rfl),?_,?_,good⟩
  · intro x xx
    refine ⟨fun xj => ⟨x,xj,(edge _ _).mpr ⟨xx,xx,rfl⟩⟩,?_⟩
    rintro ⟨y,yj,yx⟩
    exact ((edge _ _).mp yx).2.2 ▸ yj
  intro Y C F iso
  haveₛ⟨P,img,get⟩ := carry _ _ _ iso
  exact ⟨Y,P,F,img,fun A α T o lt yt ct => ⟨yt,get A α T o lt yt ct⟩⟩

theoremₛ Rwc_transfer_d.compose_l (first : Rwc_transfer_d k ω O X B c Y E e f)
    (next : Rwc_transfer_d k ω O Y E e V D d g) : ∃ h, Rwc_transfer_d k ω O X B c V D d h := by
  obtainₛ h,rel,edge := ⟪u,x ∈ X | ∃ y ∈ Y, rd_entry0_sat_l(u,y,g) ∧ rd_entry0_sat_l(y,x,f)⟫ using I
  have vx : M.MemberSubset V X := fun u uv => first.1 _ (next.1 _ uv)
  refine ⟨h,vx,?_⟩
  intro p px
  haveₛ⟨q,qy,high⟩ := first.2 p px
  haveₛ⟨r,rv,low⟩ := next.2 q qy
  refine ⟨r,rv,?_⟩
  intro J small rj
  haveₛ⟨U,mid,qu,one,im,a,l⟩ := low _ small rj
  haveₛ⟨H,big,ph,two,top,b,m⟩ := high _ mid qu
  refine ⟨H,big,ph,fun x xv => (two _ (next.1 _ xv)).trans (one x xv),?_,b.trans_l a,fun h => l (m h)⟩
  intro x xx
  refine (top x xx).trans ⟨?_,?_⟩
  · rintro ⟨y,yu,yx⟩
    have yy := mid.1 _ yu
    haveₛ⟨u,uj,uy⟩ := (im _ yy).mp yu
    exact ⟨u,uj,(edge _ _).mpr ⟨vx _ (small.1 _ uj),xx,y,yy,uy,yx⟩⟩
  rintro ⟨u,uj,ux⟩
  haveₛ⟨_,_,y,yy,uy,yx⟩ := (edge u x).mp ux
  exact ⟨y,(im _ yy).mpr ⟨u,uj,uy⟩,yx⟩

end YesMetaZFC.SetTheory.InnerModel
