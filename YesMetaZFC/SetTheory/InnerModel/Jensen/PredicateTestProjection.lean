import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestUpdate

/-! # 在下一级测试中投影

固定旧项 p 和输入 x，构造旧项 z ↦ p(⟨z,x⟩)。产生这个项码本身只用配对
和常量，故可以把 x 留为变量。对产生的项码调用新选值，非空正好判定存在性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {X L G H S T a b p q x y : M.Domain}

namespace Ra_base_d
variable (k : M.Models KP) (t : Ra_base_d X)
include t

/-- 用项本身生成一条新指令的码。 -/
theoremₛ build_l (n : Nat) (ax : M.mem a X) (bx : M.mem b X) :
    ∃ r, M.mem r X ∧ ∀ ⦃G x u v p⦄, Ra_tm_d k X G a x u → Ra_tm_d k X G b x v →
      M.mem p X → Sop_d (kp_pair_l k) n p u v → Ra_tm_d k X G r x p := by
  obtain_dep ⟨c,cx,pair⟩ := t.pair_l k ax bx
  obtain_dep ⟨r,rx,tag⟩ := t.tag_l k n cx
  refine ⟨r,rx,?_⟩
  rintro G x u v p hu hv px ⟨w,z,nz,uv,zw⟩
  exact tag (pair hu hv uv) ⟨z,(zw.mem_l M t.trans px).1,nz,zw⟩

theoremₛ curry_l (px : M.mem p X) :
    ∃ r, M.mem r X ∧ ∀ x, M.mem x X → ∃ d, M.mem d X ∧ (∀ G, Ra_tm_d k X G r x d) ∧
      ∀ ⦃G z u y⦄, M.mem z X → KPair_d M u z x → Ra_tm_d k X G p u y → Ra_tm_d k X G d z y := by
  obtain_dep ⟨i,ix,var⟩ := t.var_l k
  obtain_dep ⟨j,jx,ci⟩ := t.const_l k ix
  obtain_dep ⟨l,lx,cp⟩ := t.const_l k px
  obtain_dep ⟨a,ax,mkA⟩ := t.build_l k 0 ix ix
  obtain_dep ⟨b,bx,mkB⟩ := t.build_l k 1 jx ax
  obtain_dep ⟨r,rx,mkD⟩ := t.build_l k 2 bx lx
  refine ⟨r,rx,fun x xx => ?_⟩
  -- f 为常量 x，g 为 z ↦ ⟨z,x⟩，d 为 p ∘ g。
  obtain_dep ⟨f,fx,hf⟩ := t.closed.sop_l k 0 xx xx
  obtain_dep ⟨g,gx,hg⟩ := t.closed.sop_l k 1 ix fx
  obtain_dep ⟨d,dx,hd⟩ := t.closed.sop_l k 2 gx px
  refine ⟨d,dx,fun _ => mkD (mkB (ci xx) (mkA (var xx) (var xx) fx hf) gx hg) (cp xx) dx hd,?_⟩
  intro G z u y zx zu val
  obtain ⟨_,ux,yx⟩ := val.mem_l t.trans
  have con : Ra_tm_d k X G f z x := ra_tm_build_l t.trans t.closed fx zx xx hf rfl
  have pair : Ra_tm_d k X G g z u := ra_tm_build_l t.trans t.closed gx zx ux hg ⟨z,x,var zx,con,zu⟩
  exact ra_tm_build_l t.trans t.closed dx zx yx hd ⟨u,pair,val⟩

end Ra_base_d

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (t : Ra_base_d X)
include t

/-- 先作给定的参数变换，再在返回值上执行测试。 -/
theoremₛ Ra_tm_graph_d.precomp_l (fn : M.IsSetFunctionFromTo I G X X) (h : Ra_tm_graph_d k X G H)
    (px : M.mem p X) (qx : M.mem q X) :
    ∃ r, M.mem r X ∧ ∀ ⦃x y⦄, Ra_tm_d k X G p x y → (Ra_pos_d X H r x ↔ Ra_pos_d X H q y) := by
  obtain_dep ⟨r,rx,comp⟩ := t.comp_l k px qx
  refine ⟨r,rx,?_⟩
  intro x y v
  obtain_dep ⟨_,_,w,_⟩ := ra_tm_function_l Z t.trans t.closed fn q qx y (v.mem_l t.trans).2.2
  exact (h.pos_l Z t fn (comp v w)).trans (h.pos_l Z t fn w).symm

/-- 存在量词花费一次选值。无需把满足测试的点集当成 X 的成员。 -/
theoremₛ Ra_jump_d.project_l (wo : M.IsSetCodedWellOrder I L X)
    (fn : M.IsSetFunctionFromTo I G X X) (h : Ra_tm_graph_d k X G H)
    (jump : Ra_jump_d k X L H S) (s : Ra_tm_graph_d k X S T) (px : M.mem p X) :
    ∃ r, M.mem r X ∧ ∀ x, M.mem x X → (Ra_pos_d X T r x ↔
      ∃ z, M.mem z X ∧ ∃ u, KPair_d M u z x ∧ Ra_pos_d X H p u) := by
  obtain_dep ⟨b,bx,spec⟩ := t.curry_l k px
  obtain_dep ⟨r,rx,call⟩ := t.dispatch_l k 1 bx
  refine ⟨r,rx,fun x xx => ?_⟩
  obtain_dep ⟨d,dx,bd,applyD⟩ := spec x xx
  obtain_dep ⟨q,qx,tag⟩ := t.closed.tag_l k 1 dx
  obtain_dep ⟨o,ox,qo⟩ := jump.1.2.2 q qx
  have pos := s.pos_l Z t jump.1 (call (bd S) tag ox qo)
  have win : (∃ z, M.mem z o) ↔ ∃ z, M.mem z X ∧ Ra_win_d X L H d z := by
    exact ⟨fun ⟨z,h⟩ => ⟨z,(jump.choose_l dx tag qo z).mp h⟩,fun ⟨z,h⟩ => ⟨z,(jump.choose_l dx tag qo z).mpr h⟩⟩
  refine pos.trans (win.trans ((ra_win_iff_l Z wo).trans (exists_congr fun z => and_congr_right fun zx => ?_)))
  obtain_dep ⟨u,ux,pair⟩ := t.closed.pair_l k zx xx
  obtain_dep ⟨_,_,val,_⟩ := ra_tm_function_l Z t.trans t.closed fn p px u ux
  have eq := (h.pos_l Z t fn (applyD zx pair val)).trans (h.pos_l Z t fn val).symm
  refine eq.trans ⟨fun v => ⟨u,pair,v⟩,?_⟩
  rintro ⟨w,c,yes⟩
  exact kpair_unique_l M Z.1 c pair ▸ yes

end YesMetaZFC.SetTheory.InnerModel
