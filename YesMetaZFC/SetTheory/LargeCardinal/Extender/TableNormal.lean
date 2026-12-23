import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableUltrafilter

/-! # 由有界投影恢复扩张子正规性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y j d f P i x y a b r A V n t h H D F p u : M.Domain}
variable {α β μ E B Q s U m : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

include Z in
/-- 有界于原坐标的函数，把值附到列尾以后，沿该坐标作有界投影恰得原集合。 -/
theoremₛ ek_graph_projection_l (hw : M.IsOmega ω) (nw : M.mem n ω)
    (hi : M.mem i n) (nm : M.SuccessorOf m n) (sp : Ep_space_d d n D) (fn : Fn0_d D d f)
    (ar : Eg_arity_d d n A)
    (lt : ∀ s, M.mem s A → ∀ x y, Rd_entry_d s x f → Rd_entry_d i y s → M.mem x y) :
    ∃ B, Eg_arity_d d m B ∧ (∀ t, M.mem t B → En_graph_d n d A f t) ∧ Ex_bp_d d n i B A := by
  obtainₛ Q,qs := ⟪m ⟶ d⟫ using I
  obtainₛ B,bs := ⟪t ∈ Q | En_graph_d(n,d,A,f,t)⟫
  have type t (tb : M.mem t B) := fn0_of_function_l k ((qs t).mp ((bs t).mp tb).1)
  refine ⟨B,type,fun t h => ((bs _).mp h).2,?_⟩
  intro s
  constructor
  · intro sa
    have fs := ar _ sa
    haveₛ⟨x,xd,sx⟩ := fn.2.1 _ ((sp _).mpr fs)
    haveₛ⟨y,yd,iy⟩ := fs.2.1 _ hi
    haveₛ⟨r,t,_,ft,last⟩ := ZF.fseq_end_exists_l I Z hw nw (fn0_function_l k fs) xd
    have st := last.subset_l I
    have nx := (last.entries_l I Z.1 (fn0_function_l k fs).2.1 n x).mpr (.inr ⟨rfl,rfl⟩)
    have nr : M.SuccessorOf r n := by
      haveₛ⟨_,_,end'⟩ := last
      obtain rfl := end'.source.2.2.2.eq Z.1 ft.2.1
      obtain rfl := end'.prefix_sequence.2.2.2.eq Z.1 (fn0_function_l k fs).2.1
      exact end'.length_successor
    obtain rfl := nm.eq Z.1 nr
    have tb := (bs _).mpr ⟨(qs _).mpr ft,s,sa,st,x,xd,sx,nx⟩
    exact ⟨fs,x,xd,t,tb,st,nx,y,yd,iy,lt _ sa _ _ sx iy⟩
  rintro ⟨fs,_,_,t,tb,st,_⟩
  haveₛ⟨_,u,ua,ut,_⟩ := (bs _).mp tb
  suffices s = u from this.symm ▸ ua
  apply fs.ext_l Z.1 (ar _ ua)
  intro j jn
  haveₛ⟨x,_,jx⟩ := fs.2.1 _ jn
  haveₛ⟨y,_,jy⟩ := (ar _ ua).2.1 _ jn
  have xt : Rd_entry_d j x t := jx.imp fun p h => ⟨h.1,st _ h.2⟩
  have yt : Rd_entry_d j y t := jy.imp fun p h => ⟨h.1,ut _ h.2⟩
  exact ⟨x,jx,(fn0_function_l k (type _ tb)).1.2 _ _ _ yt xt ▸ jy⟩

include Z in
/-- 目标中被有界投影找回的延长列就是正规性见证。 -/
theoremₛ Ek_family_d.normal_l (hw : M.IsOmega ω) (full : Ek_full_d ω d X)
    (row : Ek_reflect_d ω P d μ X Y E) (fam : Ek_family_d ω d μ E F) :
    En_normal_d ω d μ F := by
  intro n a U D f i α A nw fa au sp fn ia aa lt
  haveₛ⟨_,_,table,typed,_,_,project,_⟩ := row
  haveₛ⟨ar,H,ah,hit⟩ := ((fam.at_l Z au fa) A).mp aa
  have hi := (fa.bound_l ia).1
  haveₛ⟨m,nm,mw⟩ := hw.1.2 n nw
  haveₛ⟨B,bm,graph,bp⟩ := ek_graph_projection_l Z hw nw hi nm sp fn ar lt
  haveₛ⟨Q,bq⟩ := table.total_l (full.test_l mw bm)
  have projected := project _ nw _ mw _ hi _ _ _ _ nm bq ah bm bp
  haveₛ⟨_,β,_,b,bb,ab,nb,y,_,iy,by'⟩ := (projected a).mp hit
  obtain rfl := (fn0_function_l k fa).1.2 _ _ _ ia iy
  have fb := typed _ mw _ _ bq bm b bb
  haveₛ⟨V,bv⟩ := fam.total _ _ mw fb
  exact ⟨m,b,V,β,B,mw,nm,fb,ab,nb,by',bv,((fam.at_l Z bv fb) B).mpr ⟨bm,Q,bq,bb⟩,graph⟩

end YesMetaZFC.SetTheory.LargeCardinal
