import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderTrace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteMapElementarity
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderMap
import YesMetaZFC.SetTheory.FunctionImage

/-! # 外部谓词下的相对层嵌入

取载体上的谓词迹即可使用有界初等性。源和目标上的规范序都保留，
无需把整个外部谓词或整个规范序作为层内参数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω X A L Y B P a b α β U V D E H J f g x y u v : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Ra_fin_map_d
variable (m : Ra_fin_map_d k X A Y B f)
include m

theoremₛ congr_l (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (left : ∀ x, M.mem x X → (M.mem x A ↔ M.mem x U))
    (right : ∀ y, M.mem y Y → (M.mem y B ↔ M.mem y V)) :
    Ra_fin_map_d k X U Y V f := by
  refine ⟨m.inject,m.member,m.transitive,?_,m.rud⟩
  intro x z y w xy zw h
  have src : Ra_cut_d A x z := by
    refine ra_cut_iff_l.mpr fun a => (ra_cut_iff_l.mp h a).trans (and_congr_right fun ax =>
      (left a (tx x (m.inject.1.input_mem_of_pairMember xy) a ax)).symm)
  exact ra_cut_iff_l.mpr fun b => (ra_cut_iff_l.mp (m.cut xy zw src) b).trans (and_congr_right fun by' =>
    right b (ty y (m.inject.1.output_mem_of_pairMember xy) b by'))

theoremₛ restrict_l (tx : M.TransitiveSet X) (uv : Rd_entry_d U V f)
    (res : M.IsRestrictionOf I g f U) : Ra_fin_map_d k U A V B g := by
  have fn := res.isSetFunctionFromTo m.inject.1 (tx U (m.inject.1.input_mem_of_pairMember uv))
  have src {x y} (xy : Rd_entry_d x y g) := ((res.2 x y).mp xy).2
  refine ⟨⟨⟨fn.1,fn.2.1,?_⟩,fun x y z xz yz => m.inject.2 x y z (src xz) (src yz)⟩,
    fun xy zw => m.member (src xy) (src zw),fun xy => m.transitive (src xy),
    fun xy zw => m.cut (src xy) (src zw),
    fun r {_ _ _ _ _ _ _ _} a b c d => m.rud r (src a) (src b) (src c) (src d)⟩
  intro x xu
  obtain_dep ⟨y,_,xy⟩ := fn.2.2 x xu
  exact ⟨y,(m.member (src xy) uv).mp xu,xy⟩

/-- 在非传递子集上也能沿图传递有限基闭性。 -/
theoremₛ rud_image_l (hx : M.MemberSubset H X) (cl : Rd_closed_d H)
    (im : Ev_image_d I f H J) : Rd_closed_d J := by
  intro op a b c aj bj cj v val
  obtain_dep ⟨x,xh,xa⟩ := (im a).mp aj
  obtain_dep ⟨y,yh,yb⟩ := (im b).mp bj
  obtain_dep ⟨z,zh,zc⟩ := (im c).mp cj
  obtain_dep ⟨w,wh,r⟩ := cl.exists_l k op xh yh zh
  obtain_dep ⟨u,_,wu⟩ := m.inject.1.2.2 w (hx w wh)
  exact (im v).mpr ⟨w,wh,rd_fun_unique_l Z.1 (m.rud op xa yb zc wu r) val ▸ wu⟩

theoremₛ traces_l (lev : Ra_level_d A X) (ty : M.TransitiveSet Y) (xx : M.mem x X) :
    ∃ U V c R d S, Ra_cut_d A X U ∧ Ra_cut_d B Y V ∧
      ∃ (sx : Spred_d I c X U R) (sy : Spred_d I d Y V S), Spred_s0map_d I c R d S f sx.1 sy.1 := by
  obtain_dep ⟨y,yy,xy⟩ := m.inject.1.2.2 x xx
  obtain_dep ⟨U,cu⟩ := ra_cut_exists_l k A X
  obtain_dep ⟨V,cv⟩ := ra_cut_exists_l k B Y
  obtain_dep ⟨c,R,sx⟩ := spred_exists_l I Z ⟨x,xx⟩ (fun z hz => (cu.1 z hz).1)
  obtain_dep ⟨d,S,sy⟩ := spred_exists_l I Z ⟨y,yy⟩ (fun z hz => (cv.1 z hz).1)
  obtain_dep ⟨a,oa,lx⟩ := lev
  have f' := m.congr_l Z (ja_value_trans_l K lx) ty
    (fun z h => ⟨cu.2 z h,fun p => (cu.1 z p).2⟩) (fun z h => ⟨cv.2 z h,fun p => (cv.1 z p).2⟩)
  exact ⟨U,V,c,R,d,S,cu,cv,sx,sy,f'.s0_l Z ⟨a,oa,ja_value_trace_l K oa lx cu⟩
    (ja_value_closed_l K oa (ja_value_trace_l K oa lx cu)) ty sx sy⟩

variable (s : Ra_ordered_d A X L) (t : Ra_ordered_d B Y P)
include s t

theoremₛ minimum_l {n} (φ : Delta0UnarySchema n) (ρ η : Env M n)
    (par : ∀ i, Rd_entry_d (ρ.bound i) (η.bound i) f) (xy : Rd_entry_d x y f)
    (val : φ.denote ρ x) (min : ∀ z, M.mem z X → Rd_entry_d z x L → ¬ φ.denote ρ z) :
    φ.denote η y ∧ ∀ z, M.mem z Y → Rd_entry_d z y P → ¬ φ.denote η z := by
  obtain_dep ⟨U,V,_,_,_,_,cu,cv,sx,sy,j⟩ := m.traces_l Z s.level (t.trans_l Z) (m.inject.1.input_mem_of_pairMember xy)
  obtain ⟨⟨a,oa,lx⟩,α,op,ord⟩ := s.trace_l Z cu
  obtain ⟨⟨b,ob,ly⟩,β,oq,ord'⟩ := t.trace_l Z cv
  exact j.minimum_l Z oa lx ob ly op ord oq ord' sx sy φ ρ η par xy val min

end Ra_fin_map_d
end YesMetaZFC.SetTheory.InnerModel
