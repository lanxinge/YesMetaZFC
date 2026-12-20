import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseCopy
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseReserve

/-! # 早期壳中的迭代反证必有逃逸坐标

允许早期壳选择任意迭代长度。复制从相同的初始站出发，把每一张实际低表
送到目标端。相邻两张函数图的值域界只用复制源层的传递包络。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω η τ S T n ν s d X U e P R A B B' σ j p O D E Y L r : M.Domain}
  {Φ Ψ : List Lr_formula} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_mouse_reserve_d.well_founded_l {i b V Q}
    (hw : M.IsOmega ω) (src : Lr_map_d k ω A σ Φ) (dst : Lr_map_d k ω B' p Ψ)
    (inj : M.IsSetInjectionFromTo I j B Q) (res : Dj_mouse_reserve_d k ω τ T ν B j O)
    (hit : ∀ x, M.mem x O → ∃ y, Rd_entry_d y x p)
    (commute : ∀ ⦃x z⦄, Rd_entry_d x z j → ∃ y, Rd_entry_d x y σ ∧ Rd_entry_d y z p)
    (et : Rd_entry_d η τ j) (st : Rd_entry_d S T j) (nv : Rd_entry_d n ν j)
    (first : Dj_first_d k ω η S s) (move : Dj_mouse_at_d k s n d X U) (ed : M.MemberSubset η d)
    (de : Rd_entry_d d e σ) (xp : Rd_entry_d X P σ) (ur : Rd_entry_d U R σ)
    (it : Dj_iterable_d k e P R) (sub : M.MemberSubset R P)
    (next : Dj_iterate_d k d X U i b Y V) (dom : Dj_table_domain_d η B Y L)
    (cut : M.IsRestrictionOf I r j L) (raw : Dj_gap_raw_d η Y Y r D E) : Wf_rel_d D E := by
  apply wf_of_no_desc_l Z (ZFC.dc_l I C hw)
  intro w fn down
  obtain_dep ⟨F,pts,_⟩ := raw.points_l Z hw fn
  obtain_dep ⟨a,c,H,W,J,q,z,run,tables,part,bad⟩ :=
    res.replay_l C hw inj et st nv first move ed next dom cut (dj_gap_bad_iff_l.mpr ⟨D,E,raw,fn,down,pts⟩)
  obtain_dep ⟨_,_,h,seq,desc,coords⟩ := dj_gap_bad_iff_l.mp bad
  obtain_dep ⟨_,Y',_,f,_,copy,keep⟩ :=
    run.copy_low_l Z hw src de xp ur (move.stage_l Z first.1.mouse_l).2 sub it
  obtain_dep ⟨_,_,_,V',_,_,_,_,g,_⟩ := dst.graph
  have top : Ra_delta_map_d k B' V' p := ⟨g.1,fun {_ φ} d c => dst.delta_l Z hw φ c d⟩
  refine h.escape_l Z hw seq desc copy top ?_ ?_ (fun _ h => h) coords hit
  · intro x y
    obtain_dep ⟨α,oa,lev⟩ := run.stage_l.level
    let pair : Fin 2 → M.Domain := Fin.cases x.fn (fun _ => y.fn)
    obtain_dep ⟨T,th,_,_,_,bound⟩ := dj_coord_enclosure_l Z oa lev x.member pair
      (Fin.cases x.member (fun _ => y.member))
    exact ⟨T,th,x.graph.retarget_l (fun i u h => bound i u 0 h),
      y.graph.retarget_l (fun i u h => bound i u 1 h)⟩
  · intro x y xy
    obtain ⟨xj,edge⟩ := (part.2 x y).mp xy
    obtain_dep ⟨u,xu,uy⟩ := commute edge
    obtain_dep ⟨xh,_,v,ve,low⟩ := (tables.read_l x).mp xj
    exact ⟨u,keep xh ⟨v,ed v ve,low⟩ xu,uy⟩

end YesMetaZFC.SetTheory.InnerModel
