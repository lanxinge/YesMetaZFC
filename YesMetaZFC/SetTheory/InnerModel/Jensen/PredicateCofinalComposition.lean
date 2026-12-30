import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageClosure

/-! # 有限图复合的共尾性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X Y f g x r A V h D p u B s v q y W E w : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
include Z

/-- 有限运算图的复合不要求中间载体传递，也不要求任一张图共尾。 -/
theoremₛ Ra_fin_map_d.comp_l {X U Y V T W f g}
    (p : Ra_fin_map_d k X U Y V f) (q : Ra_fin_map_d k Y V T W g) :
    ∃ h, Ra_fin_map_d k X U T W h ∧ ∀ x y z, Rd_entry_d x y f → Rd_entry_d y z g → Rd_entry_d x z h := by
  obtainₛ h, fn, read := ⟪g ∘ f⟫ via p.inject.1, q.inject.1
  have leg x y z (xy : Rd_entry_d x y f) (yz : Rd_entry_d y z g) : Rd_entry_d x z h :=
    (read x z).mpr ⟨by chaseₛ [p.inject.1] , y, xy, yz⟩
  have mid {x z} (xz : Rd_entry_d x z h) := ((read x z).mp xz).2
  have m : Ra_fin_map_d k X U T W h := by
    refine ⟨⟨fn, ?_⟩, ?_, ?_, ?_, ?_⟩
    · balance via [p.inject, q.inject]
    · intro x y r s xr ys
      haveₛ⟨_, xu, ur⟩ := mid xr
      haveₛ⟨_, yv, vs⟩ := mid ys
      balance [p.member, q.member]
    · intro x r xr t
      haveₛ⟨_, xu, ur⟩ := mid xr
      balance [q.transitive, p.transitive]
    · intro x y r s xr ys t
      haveₛ⟨_, xu, ur⟩ := mid xr
      haveₛ⟨_, yv, vs⟩ := mid ys
      balance [q.cut, p.cut]
    · intro r x y z w a b c d xa yb zc wd t
      haveₛ⟨_, xx, a'⟩ := mid xa
      haveₛ⟨_, yy, b'⟩ := mid yb
      haveₛ⟨_, zz, c'⟩ := mid zc
      haveₛ⟨_, ww, d'⟩ := mid wd
      balance [q.rud, p.rud]
  balance via []

/-- 只需逐点交换，就能给出整张复合图的双向读法。 -/
theoremₛ Ra_fin_map_d.comp_iff_l (one : Ra_fin_map_d k X A V D f) (two : Ra_fin_map_d k V D W E h)
    (all : Ra_fin_map_d k X A W E g)
    (step : ∀ x y w, Rd_entry_d x y f → Rd_entry_d y w h → Rd_entry_d x w g) :
    ∀ x w, Rd_entry_d x w g ↔ ∃ y, Rd_entry_d x y f ∧ Rd_entry_d y w h := by
  intro x w
  refine ⟨fun xw => ?_,fun ⟨_,xy,yw⟩ => step _ _ _ xy yw⟩
  haveₛ⟨_,yv,xy⟩ := one.inject.1.2.2 _ (all.inject.1.input_mem_of_pairMember xw)
  haveₛ⟨_,_,yw⟩ := two.inject.1.2.2 _ yv
  exact ⟨_,xy,all.inject.1.1.2 _ _ _ (step _ _ _ xy yw) xw ▸ yw⟩

/-- 逐次取共尾包络可能只得到两层隶属。在根上再取一次并集，
即可给出复合图的一层共尾包络。 -/
theoremₛ Ra_fin_map_d.composite_cofinal_l (cx : Rd_closed_d X)
    (one : Ra_fin_map_d k X A Y B f) (co : Ra_cofinal_d Y f)
    (two : Ra_fin_map_d k Y B V D g) (co' : Ra_cofinal_d V g)
    (fin : Ra_fin_map_d k X A V D h)
    (step : ∀ x y v, Rd_entry_d x y f → Rd_entry_d y v g → Rd_entry_d x v h) :
    Ra_cofinal_d V h := by
  intro v vv
  haveₛ⟨y,u,yu,vu⟩ := co' _ vv
  haveₛ⟨x,r,xr,yr⟩ := co _ (two.inject.1.input_mem_of_pairMember yu)
  haveₛ⟨s,_,rs⟩ := two.inject.1.2.2 _ (one.inject.1.output_mem_of_pairMember xr)
  have xs := step _ _ _ xr rs
  have xx := one.inject.1.input_mem_of_pairMember xr
  haveₛ⟨p,px,hp⟩ := cx.exists_l k .union xx xx xx
  haveₛ⟨q,_,pq⟩ := fin.inject.1.2.2 _ px
  exact ⟨p,q,pq,(fin.rud .union xs xs xs pq hp v).mpr ⟨u,(two.member yu rs).mp yr,vu⟩⟩

theoremₛ Ra_fin_map_d.cofinal_comp_l (cx : Rd_closed_d X)
    (one : Ra_fin_map_d k X A Y B f) (co : Ra_cofinal_d Y f)
    (two : Ra_fin_map_d k Y B V D g) (co' : Ra_cofinal_d V g) :
    ∃ h, Ra_fin_map_d k X A V D h ∧ Ra_cofinal_d V h ∧
      ∀ x v, Rd_entry_d x v h ↔ ∃ y, Rd_entry_d x y f ∧ Rd_entry_d y v g := by
  haveₛ⟨h,fin,step⟩ := one.comp_l Z two
  exact ⟨h,fin,one.composite_cofinal_l Z cx co two co' fin step,one.comp_iff_l Z two fin step⟩

end YesMetaZFC.SetTheory.InnerModel
