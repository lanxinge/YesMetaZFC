import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSequenceQuerySteps

/-! # 查询轨迹的末步分解
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω j d f g i x y a b r δ V z t h u v m E s K C : M.Domain}
variable {z' l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ rz_path_step_l (hw : M.IsOmega ω) (cv : Rd_closed_d V)
    (lw : M.mem l ω) (succ : M.SuccessorOf l m)
    (fn : M.IsSetFunctionFromTo I t l a) (add : Ra_fs_append_d m s t δ) (zv : M.mem z V) :
    Rz_path_d k V ω C E a l t z z' ↔
      ∃ r, M.mem r V ∧ Rz_last_d k V ω C E a m δ z r ∧ Rz_path_d k V ω C E a m s r z' := by
  have ow := hw.isOrdinal k
  have ol := ow.mem lw
  have ml := succ.predecessor_mem
  have om := ol.mem ml
  have md : Rd_entry_d m δ t := (add.entry_l Z.1).mpr (.inr ⟨rfl,rfl⟩)
  have keep {i x} (im : M.mem i m) (ix : Rd_entry_d i x t) : Rd_entry_d i x s :=
    ((add.entry_l Z.1).mp ix).resolve_right fun h => KP.mem_irrefl_d k m (h.1 ▸ im)
  constructor
  · rintro ⟨b,bw,step,f,_,ff,⟨o,_,empty,first⟩,last,rows⟩
    have fun' := fn0_function_l k ff
    haveₛ⟨g,_,fg,_,tail⟩ := ra_fs_append_decomp_l Z step fun'
    have gv := rd_finite_seq_mem_l Z hw cv zv lw fg
    have eq {i x} (il : M.mem i l) (ix : Rd_entry_d i x f) : Rd_entry_d i x g :=
      ((tail.entry_l Z.1).mp ix).resolve_right fun h => KP.mem_irrefl_d k l (h.1 ▸ il)
    haveₛ⟨j,_,jm,u,_,mu,r,rv,y,_,mr,jy,end'⟩ := rows m ml
    obtain rfl := Structure.SuccessorOf.eq Z.1 jm succ
    obtain rfl := fn.1.2 _ _ _ mu md
    obtain rfl := fun'.1.2 _ _ _ jy last
    have oj := ol.empty_mem_of_nonempty k ⟨m,ml⟩ empty
    refine ⟨r,rv,end',j,lw,succ,g,gv,fn0_of_function_l k fg,⟨o,oj,empty,eq oj first⟩,
      eq ml mr,fun i im => ?_⟩
    have il := ol.transitive _ ml _ im
    haveₛ⟨v,vb,vi,x,xa,ix,r,rv,y,yv,ir,vy,op⟩ := rows i il
    have vj : M.mem v j := ((step v).mp vb).resolve_right fun h => by
      obtain rfl := Z.1.eq_of_same_members v j h
      exact KP.mem_irrefl_d k m ((vi.predecessor_eq Z.1 (om.mem im) succ) ▸ im)
    exact ⟨v,vj,vi,x,xa,keep im ix,r,rv,y,yv,eq il ir,eq vj vy,op⟩
  rintro ⟨r,rv,out,b,_,step,g,_,fg,⟨o,ob,empty,first⟩,last,rows⟩
  obtain rfl := Structure.SuccessorOf.eq Z.1 succ step
  haveₛ⟨d,dl,dw⟩ := hw.1.2 _ lw
  haveₛ⟨f,ff,app⟩ := Combinatorics.tr_append_l I k ol dl (fn0_function_l k fg) zv
  have fv := rd_finite_seq_mem_l Z hw cv zv dw ff
  have up {i y} (iy : Rd_entry_d i y g) : Rd_entry_d i y f := (app _ _).mpr (.inl iy)
  have end' : Rd_entry_d l z f := (app _ _).mpr (.inr ⟨rfl,rfl⟩)
  refine ⟨d,dw,dl,f,fv,fn0_of_function_l k ff,
    ⟨o,(dl _).mpr (.inl ob),empty,up first⟩,end',fun i il => ?_⟩
  rcases (succ _).mp il with im | eq
  · haveₛ⟨j,jl,ji,x,xa,ix,u,uv,v,vv,iu,jv,op⟩ := rows i im
    exact ⟨j,(dl _).mpr (.inl jl),ji,x,xa,(add.entry_l Z.1).mpr (.inl ix),
      u,uv,v,vv,up iu,up jv,op⟩
  obtain rfl := Z.1.eq_of_same_members i m eq
  exact ⟨l,dl.predecessor_mem,succ,δ,fn.output_mem_of_pairMember md,md,r,rv,z,zv,up last,end',out⟩

end YesMetaZFC.SetTheory.InnerModel
