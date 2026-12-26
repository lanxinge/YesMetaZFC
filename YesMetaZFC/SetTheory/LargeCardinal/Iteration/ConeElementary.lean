import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ConeFactor

/-! # 原关系锥上的完全初等性判据 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d f g P i x a b r h H p : M.Domain}
variable {u α B Q T W G π O C v y w l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (diag : It_diagram_d I ω α T O G) (branch : It_branch_d α T B)
    (cone : It_cone_d I ω B O G c Y S H) (out : It_realizer_d Z B O G W Q P)
    (map : It_factor_d k H P Y W π)
include Z diag branch cone out map

/-- 覆盖锥到任意相容原关系图族的因子完全初等，当且仅当每一站的实现完全初等。
使用模型内部的公式码及赋值，因此结论包括所有非标准程序。 -/
theoremₛ It_factor_d.elementary_iff_l (hw : M.IsOmega ω) (mw : Smdl_d I e W Q) :
    Smap_d I ω c e Y W π ↔ It_embedding_d I ω B O G e W Q P := by
  constructor
  · intro lift
    refine ⟨mw,out.function,out.domain,?_,out.commute⟩
    intro i h d X R hi ic mx
    haveₛ⟨f,fi⟩ := (cone.domain i).mp ((out.domain _).mpr ⟨h,hi⟩)
    have leg := cone.elementary _ _ _ _ _ fi ic mx
    haveₛ⟨l,full,comp⟩ := smap_comp_kp_l k leg lift
    have fn := (out.maps _ _ _ _ _ hi ic mx).1
    have eq : l = h := by
      apply (fn0_of_function_l k full.1.1).ext_l Z.1 fn
      intro x xx
      chaseₛ [fn] at x as ⟨w,_,xw⟩
      chaseₛ [leg.1] at x as ⟨y,_,xy⟩
      exact ⟨w,(comp x w).mpr ⟨y,xy,map.commute fi hi xy xw⟩,xw⟩
    exact eq ▸ full
  intro target
  haveₛ⟨y,yy⟩ := cone.model.2.1
  haveₛ⟨r,f,_,fr,_⟩ := cone.cover y yy
  haveₛ⟨_,_,_,_,_,_,_,C,_,_,sys,elem,lim,model⟩ :=
    it_branch_data_l Z hw diag branch ⟨r,(cone.domain r).mpr ⟨f,fr⟩⟩
  haveₛ⟨a,left,old⟩ := it_embedding_factor_l Z hw diag branch.subset sys elem lim model cone.toIt_embedding_d
  haveₛ⟨b,right,new⟩ := it_embedding_factor_l Z hw diag branch.subset sys elem lim model target
  -- 同一个带标号商给出两张图。覆盖性把第一张提升为满射。
  have lift y (yy : M.mem y Y) : ∃ u, M.mem u C ∧ Rd_entry_d u y a ∧
      ∃ w, Rd_entry_d u w b ∧ Rd_entry_d y w π := by
    haveₛ⟨i,g,x,gi,xy⟩ := cone.cover _ yy
    have ib := (cone.domain i).mpr ⟨g,gi⟩
    haveₛ⟨h,hi⟩ := (out.domain i).mp ib
    haveₛ⟨d,X,R,ic,mx⟩ := diag.model_l Z (branch.subset _ ib)
    have xx := (cone.elementary _ _ _ _ _ gi ic mx).1.1.input_mem_of_pairMember xy
    haveₛ⟨w,_,xw⟩ := (out.maps _ _ _ _ _ hi ic mx).1.2.1 _ xx
    haveₛ⟨p,pair⟩ := I.total i x
    have tag := (sys.tags.nodes p).mpr ⟨i,x,ib,pair,d,X,R,ic,mx.1,xx⟩
    chaseₛ [lim.projection] at p as ⟨u,uc,pu⟩
    exact ⟨u,uc,old _ _ _ _ _ _ pair gi pu xy,w,new _ _ _ _ _ _ pair hi pu xw,map.commute gi hi xy xw⟩
  haveₛ⟨inv,bij,back⟩ := ZF.exists_inverseBijectionWithPairs Z I
    ⟨left.1,fun y yy => (lift y yy).imp fun _ h => ⟨h.1,h.2.1⟩⟩
  have reverse := smap_of_iso_l I Z hw cone.model model bij fun x y u v xu yv =>
    (left.relation_l I Z hw model cone.model ((back x u).mp xu) ((back y v).mp yv)).symm
  haveₛ⟨j,full,comp⟩ := smap_comp_kp_l k reverse right
  have eq : j = π := by
    apply (fn0_of_function_l k full.1.1).ext_l Z.1 (fn0_of_function_l k map.graph)
    intro y yy
    haveₛ⟨u,_,uy,w,uw,yw⟩ := lift y yy
    exact ⟨w,(comp y w).mpr ⟨u,(back y u).mpr uy,uw⟩,yw⟩
  exact eq ▸ full

end YesMetaZFC.SetTheory.LargeCardinal
