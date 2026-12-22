import YesMetaZFC.SetTheory.LargeCardinal.Extender.FragmentDiagonal
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedNames

/-! # 扩张子片段的出现高度

给定原层的任一集合 B，有一个低层切点 i。凡测试池包含 J_i 的完整片段，
都不属于 B。证明在原层中对 B 能解出的全部 χ 子集作一次对角化，
再用对角集的单个低名字确定 i。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ l m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}

variable {U W : M.Domain}

include Z in
private theoremₛ eg_window_l (lim : M.IsLimitOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (wx : M.mem w X) (xx : M.mem x X) (yx : M.mem y X) (zx : M.mem z X) :
    ∃ i U, M.mem i β ∧ InnerModel.Ja_value_d A i U ∧ M.mem w U ∧ M.mem x U ∧ M.mem y U ∧ M.mem z U := by
  have cl := (ja_value_closed_l K lim.1 lx).1
  obtain_dep ⟨p,px,wx'⟩ := cl.pair_l k wx xx
  obtain_dep ⟨q,qx,yz⟩ := cl.pair_l k yx zx
  obtain_dep ⟨u,ux,pq⟩ := cl.pair_l k px qx
  obtain_dep ⟨i,ib,U,lu,uu⟩ := (ja_limit_l K lim lx u).mp ux
  have tr := ja_value_trans_l K lu
  obtain ⟨pu,qu⟩ := po_pair_bound_l tr uu pq
  obtain ⟨wu,xu⟩ := po_pair_bound_l tr pu wx'
  exact ⟨i,U,ib,lu,wu,xu,po_pair_bound_l tr qu yz⟩

theoremₛ Eg_hull_d.occurrence_l (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (lb : M.IsLimitOrdinal b) (lv : InnerModel.Ja_value_d A b V)
    (vx : M.mem V X) (agree : Ra_agree_d d V X)
    (cv : M.mem C V) (dc : M.MemberSubset d C) (ce : Rd_entry_d C E j) (xe : M.MemberSubset X E)
    (wx : M.mem ω X) (cx : M.mem χ X) (small : Ra_enumerable_d χ X)
    (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d') (ty : M.TransitiveSet Y)
    (cd : M.MemberSubset χ d') (cl : M.MemberSubset χ L) (ol : M.IsOrdinal L)
    (bound : Eg_bound_d ω X j d L χ) (span : Eg_hull_d ω X j d L Y) (trace : Eg_trace_d ω d L X j F)
    (bx : M.mem B X) :
    ∃ i U, M.mem i b ∧ InnerModel.Ja_value_d A i U ∧
      ∀ W R, M.MemberSubset U W → Eg_piece_d ω χ F W R → ¬ M.mem R B := by
  have src := ja_generated_source_l Z hw lim.1 lx crit.source
  have low := ja_generated_source_l Z hw lb.1 lv agree.index
  obtain_dep ⟨m,f,one,mw,fv,⟨D,sp,fn⟩,proj⟩ := crit.projection_l Z hw src emb low agree.index agree.sub
  have fun' : Ep_fun_d d C m f := ⟨D,sp,fn.mono_target_l dc⟩
  obtain_dep ⟨h,h',hb,lh,bh,vh,wh,ch⟩ := eg_window_l Z lim lx bx vx wx cx
  have hx := ja_value_mem_l K hb lh lx
  have th := ja_value_trans_l K lh
  have close := (ja_value_closed_l K (lim.1.mem hb) lh).1
  obtain_dep ⟨x,xx,_,diag⟩ := eg_diagonal_l Z lim.1 lx small wx crit.source cx (agree.sub _ cv)
    hx (src.transitive _ wx _ mw) (agree.sub _ fv)
  obtain_dep ⟨n,a,g,⟨nw,inj,gv,gn⟩,val⟩ :=
    (span.names_iff_l Z hw src emb crit ty cd ol bound lb.1 lv agree cv ce x).mp (xe _ xx)
  obtain_dep ⟨i,U,ib,lu,du,cu,fu,gu⟩ := eg_window_l Z lb lv agree.index cv fv gv
  refine ⟨i,U,ib,lu,fun W R uw piece rb => ?_⟩
  have uv := ja_value_mem_l K ib lu lv
  have ah := rd_finite_seq_mem_l Z hw close ch nw (fn0_function_l k (inj.1.mono_target_l (th _ ch)))
  obtain_dep ⟨w,hh,read⟩ := eg_replay_l Z th close wh (th _ vh _ uv) (th _ bh _ rb) nw ah gu d χ C m f
  have name : Eg_name_d ω U d χ C n a g := ⟨nw,inj,gu,gn⟩
  exact diag w hh fun y yc => (read y).trans
    (piece.decode_l Z hw (lb.1.mem ib) lu du cu (src.transitive _ (agree.sub U uv))
      src emb crit cd cl trace th close ch one mw fu fun' proj name val uw yc)

end YesMetaZFC.SetTheory.LargeCardinal
