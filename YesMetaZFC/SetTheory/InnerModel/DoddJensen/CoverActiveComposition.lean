import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveBasic

/-! # 同级程序的复合和配对保持

在首个检测等级上只搬运常值。严格较低的等级还允许中间值随坐标变化，
此时对每个子程序在同一支撑上构造其返回值代表。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Dj_active_lift_m
open Definitional.Project
universe u
variable {M : Structure.{u}} {ω η B j θ V W Y P m F G H F' G' H' : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
variable (h : Dj_active_lift_m k ω η B j θ V W Y P)
local_alias "Match" => Dj_match_d η W h.Ξ j h.target.F h.target.B h.target.g h.n
variable (mf : Rd_entry_d m F P) (mg : Rd_entry_d m G P)
  (left : Match m F F') (right : Match m G G')
include h mf mg left right

theoremₛ compose_l (fn : Fn0_d h.target.U h.target.U F') (gn : Fn0_d h.target.U h.target.U G')
    (hn : Fn0_d h.target.U h.target.U H') (src : Cp0_d W W W F G H)
    (dst : ∀ ⦃x y z⦄, Rd_entry_d x y F' → Rd_entry_d y z G' → Rd_entry_d x z H') :
    Match m H H' := by
  have ff := h.toRa_measured_m.bound_l Z mf
  have gg := h.toRa_measured_m.bound_l Z mg
  constructor
  · intro x y z w xy xz yw
    obtain_dep ⟨a,xa,az⟩ := (src.entry_l ff gg).mp xz
    obtain_dep ⟨b,bu,yb⟩ := fn.2.1 y (hn.bound_l yw).1
    obtain_dep ⟨c,_,bc⟩ := gn.2.1 b bu
    exact (fn0_function_l k hn).1.2 _ _ _ (dst yb bc) yw ▸
      right.1 a b z c (left.1 x y a b xy xa yb) az bc
  intro mn
  apply dj_tracks_l Z h.target
  intro s x z hit
  obtain_dep ⟨y,xy,run⟩ := (left.2 mn).apply_l Z (h.call_l Z mn mf) x
  apply dst xy
  apply (right.2 mn).read_l Z
  refine (s.win.inter_l Z (s.win.principal_l Z s.coord) hit).mono_l ?_
  rintro i ⟨iv,call⟩ b c ib ic
  obtain_dep ⟨a,_,ia⟩ := x.row_l iv
  exact (src.value_l ff gg (run i iv a b ia ib)).mp (call a c ia ic)

theoremₛ pair_l (fn : Fn0_d h.target.U h.target.U F') (gn : Fn0_d h.target.U h.target.U G')
    (hn : Fn0_d h.target.U h.target.U H') (src : Ra_zip_d W F G H)
    (dst : ∀ ⦃x a b p⦄, Rd_entry_d x a F' → Rd_entry_d x b G' → KPair_d M p a b → Rd_entry_d x p H') :
    Match m H H' := by
  let t := h.target
  constructor
  · intro x y p q xy xp yq
    obtain_dep ⟨a,_,b,_,xa,xb,tag⟩ := src.2 x p xp
    obtain_dep ⟨u,_,yu⟩ := fn.2.1 y (hn.bound_l yq).1
    obtain_dep ⟨v,_,yv⟩ := gn.2.1 y (hn.bound_l yq).1
    obtain_dep ⟨c,_,pc⟩ := t.map.inject.1.2.2 p (src.1.bound_l xp).2
    have au := left.1 x y a u xy xa yu
    have bv := right.1 x y b v xy xb yv
    have pair : KPair_d M c u v := by
      transferₛ from tag via t.map.delta using [pc,au,bv,kpair0_delta_l] reading kpair0_sat_l
    exact (fn0_function_l k hn).1.2 _ _ _ (dst yu yv pair) yq ▸ pc
  intro mn
  apply dj_tracks_l Z t
  intro s x p hit
  obtain_dep ⟨y,xy,eval⟩ := (left.2 mn).apply_l Z (h.call_l Z mn mf) x
  obtain_dep ⟨z,xz,run⟩ := (right.2 mn).apply_l Z (h.call_l Z mn mg) x
  refine dst xy xz ?_
  obtain_dep ⟨i,⟨iv,call⟩,pair⟩ := s.win.realize_l Z
    (s.win.inter_l Z (s.win.principal_l Z s.coord) hit) (p.pair_l Z y z)
  obtain_dep ⟨w,_,iw⟩ := x.row_l iv
  obtain_dep ⟨q,_,iq⟩ := p.row_l iv
  obtain_dep ⟨u,_,iu⟩ := y.row_l iv
  obtain_dep ⟨v,_,iv'⟩ := z.row_l iv
  obtain_dep ⟨a,_,b,_,wa,wb,ab⟩ := src.2 w q (call w q iw iq)
  have au := (fn0_function_l k (h.toRa_measured_m.bound_l Z mf)).1.2 w a u wa (eval i iv w u iw iu)
  have bv := (fn0_function_l k (h.toRa_measured_m.bound_l Z mg)).1.2 w b v wb (run i iv w v iw iv')
  exact (pair q u v iq iu iv').mp (au ▸ bv ▸ ab)

end YesMetaZFC.SetTheory.InnerModel.Dj_active_lift_m
