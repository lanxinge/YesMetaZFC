import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTraceExternal

/-! # 原失败壳上第一个非局部操作

第一步在 H 上的所有小截面都仍在 H。故最早跳跃严格晚于
内部第一步，且不能由换位、布尔运算或配对本身触发。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ τ κ η B j A Q U S P E F T H Y R a : M.Domain}
  {Φ : List Lr_formula}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
include Z

/-- 第一次加 H 本身作为参数时，H 同时是传递且 rud 封闭的。
H 作为关系在 H 中每列均为全列，不会添加旧集合的新截面。 -/
theoremₛ dj_first_local_l (tr : M.TransitiveSet H) (cl : Rd_closed_d H)
    (room : ∀ D, M.mem D H → ∃ W, M.mem W H ∧ M.TransitiveSet W ∧ M.mem D W)
    (su : M.SuccessorOf S H) {x y z t} {r : Rd_sym}
    (xs : M.mem x S) (ys : M.mem y S) (op : Rd_fun_d r x y z t) :
    Dj_local_trace_d H t := by
  have good := dj_trace_successor_l Z tr (fun _ u => u)
    (fun _ ah _ dh _ cut => dj_closed_cut_l Z cl ah dh cut) su
  apply Classical.byContradiction
  intro fail
  obtain ⟨ex,kind⟩ := dj_trace_external_l Z cl tr room (good x xs) (good y ys) op fail
  have eq := Z.1.eq_of_same_members x H (((su x).mp xs).resolve_left ex)
  subst x
  have edge w a (wh : M.mem w H) (ah : M.mem a H) : Rd_entry_d w a H := by
    obtain_dep ⟨p,tag⟩ := I.total w a
    exact ⟨p,tag,cl .opair w a w wh ah wh p (rd_opair_value_l Z.1 tag)⟩
  apply fail
  intro D dh X cut
  have all (law : ∀ w, M.mem w D → M.mem w t) : M.mem X H := by
    have same := Z.1.eq_of_same_members X D fun w =>
      ⟨fun wx => (cut.1 w wx).1, fun wd => cut.2 w wd (law w wd)⟩
    exact same.symm ▸ dh
  have none (law : ∀ w, M.mem w D → M.mem w t → False) : M.mem X H := by
    exact cl .diff D D D dh dh dh X fun w =>
      ⟨fun wx => (law w (cut.1 w wx).1 (cut.1 w wx).2).elim,fun u => (u.2 u.1).elim⟩
  rcases kind with rfl | rfl | rfl | ⟨rfl,ny⟩
  · refine all fun w wd => ?_
    have wh := tr D dh w wd
    obtain_dep ⟨p,ph,pair⟩ := cl.exists_l k .pair wh wh wh
    exact (op w).mpr ⟨p,ph,(pair w).mpr (.inl rfl)⟩
  · exact all fun w wd => (op w).mpr ⟨D,edge D w dh (tr D dh w wd)⟩
  · apply none
    intro w wd wt
    obtain_dep ⟨u,uy,fib⟩ := (op w).mp wt
    have uh : M.mem u H := by
      rcases (su y).mp ys with yh | eq
      · exact tr y yh u uy
      exact (eq u).mp uy
    exact KP.mem_irrefl_d k w ((fib w).mpr (edge w u (tr D dh w wd) uh))
  · exact none fun w _ wt => ny (po_pair_bound_l tr ((op w).mp wt).choose_spec.2
      ((op w).mp wt).choose_spec.1).2

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
  (bad : Dj_failure_d k ω μ τ T)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
  (gap : Ra_first_gap_d R η E a H Y) (eh : M.MemberSubset E H)
include hw inf hd bad g gap eh

theoremₛ Dj_reduction_d.first_trace_l (small : Dj_local_trace_d E R) :
    ∃ G i n L V W, Dj_trace_window_d k ω R E H Y G i n L V W ∧
      (∃ o, M.mem o i) ∧ M.mem H L ∧
      ∃ r x y z t, M.mem x W ∧ M.mem y W ∧ M.mem z W ∧ ¬ M.mem x E ∧
        (r = Rd_sym.union ∨ r = .range ∨ r = .fibers ∨ (r = .fiber ∧ ¬ M.mem y E)) ∧
        Rd_fun_d r x y z t ∧ M.mem t V ∧ ¬ Dj_local_trace_d E t := by
  have cl := g.part_closed_l C hw inf hd bad
  have base := g.trace_start_l C hw inf hd bad gap eh
  have th := ja_value_trans_l K gap.level
  obtain_dep ⟨b,be,t,ty,low,new⟩ := gap.new
  have bp := ((g.part_height_l C hw inf hd bad b).mp be).1
  obtain_dep ⟨D,de,sq⟩ := ja_prod_l k cl bp bp
  have outside : ¬ Dj_local_trace_d E t := by
    intro old
    apply new
    rcases (ra_bounded_iff_l sq).mp low with tb | td
    · exact old b bp t ⟨fun x xt => ⟨tb x xt,xt⟩,fun _ _ xt => xt⟩
    exact old D de t ⟨fun x xt => ⟨td x xt,xt⟩,fun _ _ xt => xt⟩
  obtain_dep ⟨G,i,n,L,V,W,w⟩ := dj_trace_rank_l Z hw g.sourceTrans eh th gap.step base ⟨t,ty,outside⟩
  obtain_dep ⟨r,x,y,z,u,xw,yw,zw,op,uv,fail⟩ := w.operation_l Z cl small
  have room D (h : M.mem D E) : ∃ J, M.mem J E ∧ M.TransitiveSet J ∧ M.mem D J := by
    obtain_dep ⟨L,_,_,le,_,_,tl,dl,_⟩ := g.part_inside_l C hw inf hd bad (x := D) h
    exact (show ∃ J, M.mem J E ∧ M.TransitiveSet J ∧ M.mem D J from ⟨L,le,tl,dl⟩)
  have ex := dj_trace_external_l Z cl g.sourceTrans room (w.good _ xw) (w.good _ yw) op fail
  obtain_dep ⟨P₀,fn⟩ := w.run
  have pos : ∃ o, M.mem o i := by
    apply Classical.byContradiction
    intro empty
    have eq := fn.1.2 i H L (w.zero i fun o oi => empty ⟨o,oi⟩) w.lower
    have add : M.SuccessorOf W H := eq.symm ▸ w.add
    have good := dj_first_local_l Z th (ja_value_closed_l K gap.ordinal gap.level).1
      (fun _ h => ja_transitive_enclosure_l Z gap.level h) add xw yw op
    exact fail fun X xe A' cut => base A' (good X (eh _ xe) A' cut) X xe A'
      ⟨fun z h => ⟨(cut.1 z h).1,h⟩,fun _ _ h => h⟩
  have iw := fn.input_mem_of_pairMember w.lower
  have inc := ZF.cc_increasing_of_successor_l I Z hw fn (fun i j X Y s ix jy =>
    (ra_micro_spec_l k (w.advance i j X Y s ix jy)).1)
  have hl : M.mem H L := by
    obtain_dep ⟨o,empty,ow⟩ := hw.1.1
    obtain_dep ⟨p,po,pw⟩ := hw.1.2 o ow
    obtain_dep ⟨J,_,pj⟩ := fn.2.2 p pw
    have hj := (ra_micro_spec_l k (w.advance o p H J po (w.zero o empty) pj)).2
    rcases KP.ordinal_trichotomy_l k ((hw.isOrdinal k).mem pw) ((hw.isOrdinal k).mem iw)
      with eq | pi | ip
    · exact fn.1.2 p J L pj (eq.symm ▸ w.lower) ▸ hj
    · exact inc p i J L pi pj w.lower H hj
    rcases (po i).mp ip with io | same
    · exact (empty i io).elim
    obtain_dep ⟨q,qi⟩ := pos
    exact (empty q ((same q).mp qi)).elim
  exact ⟨G,i,n,L,V,W,w,pos,hl,r,x,y,z,u,xw,yw,zw,ex.1,ex.2,op,uv,fail⟩

end YesMetaZFC.SetTheory.InnerModel
