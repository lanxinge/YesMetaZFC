import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageMoveIterable
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseCopyOrder

/-! # 同步复制移动后的测度

长超幂图在任意同长实际比较上给出一个新的共尾图。
末端测度序数相同并不表示这张图是恒等图：它仍把 κ 送到 δ。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω κ δ H W T V m d : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {θ A G B N : M.Domain}

theoremₛ Dj_shift_d.move_copy_l (hw : M.IsOmega ω)
    (wh : M.MemberSubset W H) (vt : M.MemberSubset V T)
    (s : Dj_shift_d Z κ δ H W d T V m)
    (kd : M.mem κ δ) (dd : M.mem δ d) (mv : Rd_entry_d κ δ m)
    (u : Dj_iterate_d k δ H W θ θ A G) (v : Dj_iterate_d k d T V θ θ B N) :
    ∃ p t g, Dj_shift_d Z δ δ H W θ A G p ∧ Dj_shift_d Z d d T V θ B N t ∧
      Dj_copy_square_d m p t g ∧ Dj_shift_d Z κ θ A G θ B N g ∧ Rd_entry_d κ δ g := by
  obtain_dep ⟨α,L,Q,D,U,R,c,P,sa,hs,x⟩ := u
  obtain_dep ⟨β,l,q,D',U',R',e,E,sb,ht,y⟩ := v
  obtain rfl := Z.1.eq_of_same_members β α (fun i => (sb i).trans (sa i).symm)
  have h := (dj_history0_iff_l k).mp hs
  have h' := (dj_history0_iff_l k).mp ht
  obtainₛ z, zero := ⟪∅[M]⟫
  have ht' := sa.predecessor_mem
  have oa := h.diagram.order.ordinal
  have hz := oa.empty_mem_of_nonempty k ⟨θ,ht'⟩ zero
  have le := (oa.compare_eq_l Z.1 hz ht').imp_right fun t => t.resolve_right (zero θ)
  obtain_dep ⟨p,zp⟩ := h.map_l hz ht' le
  obtain_dep ⟨t,zt⟩ := h'.map_l hz ht' le
  obtain_dep ⟨_,_,a⟩ := h.root_at_l ⟨θ,ht'⟩ zero
  obtain_dep ⟨_,_,b⟩ := h'.root_at_l ⟨θ,ht'⟩ zero
  have src := (h.stages _ _ _ _ _ _ a).1
  have dst := (h'.stages _ _ _ _ _ _ b).1
  have sx := s.elementary_l Z src dst wh vt
  obtain_dep ⟨g,sq,sg,sn,gm⟩ := h.copy_leg_l Z h' wh vt sx s.2.2.1 zero zp zt x y
  have p' := h.shift_l Z hw wh zp a x (fun _ i => i)
  have t' := h'.shift_l Z hw vt zt b y (fun _ i => i)
  obtain_dep ⟨_,_,la⟩ := (h.stages _ _ _ _ _ _ x).1.level
  obtain_dep ⟨_,_,lb⟩ := (h'.stages _ _ _ _ _ _ y).1.level
  have fin := gm.fin_map_l k sg sn (ja_value_trans_l K la) (ja_value_trans_l K lb)
  have kd' : M.MemberSubset κ θ := fun i hi => p'.2.2.2.2.1 i (s.2.2.2.1 i hi)
  refine ⟨p,t,g,p',t',sq,⟨(ra_fin_map_iff_l k).mpr fin,?_,sq _ _ _ _ s.2.2.1 p'.2.2.1 t'.2.2.1,
    kd',kd',fun i hi => sq _ _ _ _ (s.2.2.2.2.2 i hi) (p'.2.2.2.2.2 i (s.2.2.2.1 i hi))
      (t'.2.2.2.2.2 i (s.2.2.2.2.1 i hi))⟩,
    sq _ _ _ _ mv (p'.2.2.2.2.2 _ kd) (t'.2.2.2.2.2 _ dd)⟩
  intro r rb
  obtain_dep ⟨w,w',ww,rw⟩ := t'.2.1 r rb
  have f := (ra_fin_map_iff_l k).mp s.1
  have ft := (ra_fin_map_iff_l k).mp t'.1
  have fp := (ra_fin_map_iff_l k).mp p'.1
  have wt := ft.inject.1.input_mem_of_pairMember ww
  obtain_dep ⟨Y,Y',yy,_,tr,inc⟩ := f.cover_l Z src.level dst.level s.2.1 [w]
    (by simpa using wt) ⟨w,wt⟩
  obtain_dep ⟨Z',_,yz⟩ := fp.inject.1.2.2 Y (f.inject.1.input_mem_of_pairMember yy)
  obtain_dep ⟨Z'',_,yz'⟩ := ft.inject.1.2.2 Y' (f.inject.1.output_mem_of_pairMember yy)
  exact ⟨Z',Z'',sq _ _ _ _ yy yz yz',
    ft.transitive yz' tr w' ((ft.member ww yz').mp (inc w (by simp))) r rw⟩

end YesMetaZFC.SetTheory.InnerModel
