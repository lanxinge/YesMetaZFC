import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTestInstructions

/-! # 逐点执行随坐标变化的项码

在目标层的项码上作遗传归纳。两个子项都可以在同一坐标上表示，故能逐步
构造返回值代表。只要求原始操作在当前等级可调用，不要求同级统一求值器
可作为自己的子程序。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {R η L a X N r G S Ξ c E d A Q : M.Domain}

variable (k : M.Models KP) in
set_predicate Dj_exec_d / dj_exec_m (X U r W ξ F B G S p) in M using k,k.1 :=
  ⟪∀ d ∈ W, ∀ f ∈ W, ∀ x, Dj_output_d(F,B,d,ξ,p) → Dj_output_d(F,B,f,ξ,x) →
    ∃ g ∈ W, ∃ y, Dj_output_d(F,B,g,ξ,y) ∧ Ra_tm_d(U,S,p,x,y) ∧
    ∃ A E, rd_entry0_sat_l(A,E,r) ∧ ξ ∈ E ∧ ∀ i ∈ A, ∀ b v w,
      rd_entry0_sat_l(i,b,d) → rd_entry0_sat_l(i,v,f) → rd_entry0_sat_l(i,w,g) → Ra_tm_d(X,G,b,v,w)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {t : Dj_collapse_m k R η L a X N r Ξ} {src : Spred_d I c X R E} {dst : Spred_d I d t.U A Q}
  (law : Dj_pred_los_d t src dst) {s : Dj_site_m t}
local_alias "Src" => smdl_structure_l I (R := E) src.1.2.1
local_alias "Dst" => smdl_structure_l I (R := Q) dst.1.2.1
local_alias "V" => Dj_val_m s
local_alias "Run" => Dj_exec_d k X t.U r s.W s.ξ t.F t.B G S

theoremₛ Dj_exec_d.read_l (d x : V) (run : Run d.val) :
    ∃ y : V, Ra_tm_d k t.U S d.val x.val y.val ∧ d.three_d x y (Ra_tm_d k X G) := by
  obtain_dep ⟨g,gw,y,gy,val,rows⟩ := run d.fn d.member x.fn x.member x.val d.out x.out
  exact ⟨⟨g,y,gw,gy⟩,val,rows⟩

include law

private theoremₛ dj_exec_step_l (tr : Dj_tracks_d η X Ξ r t.F t.B G S)
    (call : Dj_callable_d t G)
    (p l q : V) (il : Run l.val) (iq : Run q.val)
    {n : Nat} (hn : n < 5) (op : Sop_d I n p.val l.val q.val)
    (shape : p.three_d l q (Sop_d I n)) (x : V) :
    ∃ y : V, Ra_tm_d k t.U S p.val x.val y.val ∧ p.three_d x y (Ra_tm_d k X G) := by
  have b := ja_base_l K t.family.ordinal t.family.level src.1.2.1
  have target {y : V} (val : Ra_tm_body_d k t.U S l.val q.val x.val y.val n) :=
    ra_tm_build_l t.iso.transitive (law.closed_l Z).1 p.inside_l x.inside_l y.inside_l op val
  have rows := s.win.inter_l Z (s.win.principal_l Z s.coord) shape
  match n with
  | 0 =>
    refine ⟨l,target (y := l) rfl,rows.mono_l ?_⟩
    intro i hit a u v ia iu iv
    obtain_dep ⟨w,_,iw⟩ := q.row_l hit.1
    exact ra_tm_build_l b.trans b.closed (p.mem_l ia) (x.mem_l iu) (l.mem_l iv)
      (hit.2 a v w ia iv iw) rfl
  | 1 =>
    obtain_dep ⟨u,lu,hl⟩ := il.read_l Z l x
    obtain_dep ⟨v,qv,hq⟩ := iq.read_l Z q x
    obtain_dep ⟨y,pair,read⟩ := u.pack_l Z law v
    refine ⟨y,target (y := y) ⟨_,_,lu,qv,pair⟩,(s.win.inter_l Z rows (s.win.inter_l Z (s.win.inter_l Z hl hq) read)).mono_l ?_⟩
    rintro i ⟨⟨iv,code⟩,⟨left,right⟩,zip⟩ d a w id' ia iw
    obtain_dep ⟨r,_,ir⟩ := l.row_l iv
    obtain_dep ⟨e,_,ie⟩ := q.row_l iv
    obtain_dep ⟨c,_,ic⟩ := u.row_l iv
    obtain_dep ⟨z,_,iz⟩ := v.row_l iv
    exact ra_tm_build_l b.trans b.closed (p.mem_l id') (x.mem_l ia) (y.mem_l iw)
      (code d r e id' ir ie) ⟨c,z,left _ _ _ ir ia ic,right _ _ _ ie ia iz,zip w c z iw ic iz⟩
  | 2 =>
    obtain_dep ⟨u,lu,hl⟩ := il.read_l Z l x
    obtain_dep ⟨y,qy,hq⟩ := iq.read_l Z q u
    refine ⟨y,target (y := y) ⟨_,lu,qy⟩,(s.win.inter_l Z rows (s.win.inter_l Z hl hq)).mono_l ?_⟩
    rintro i ⟨⟨iv,code⟩,left,right⟩ d a w id' ia iw
    obtain_dep ⟨r,_,ir⟩ := l.row_l iv
    obtain_dep ⟨e,_,ie⟩ := q.row_l iv
    obtain_dep ⟨c,_,ic⟩ := u.row_l iv
    exact ra_tm_build_l b.trans b.closed (p.mem_l id') (x.mem_l ia) (y.mem_l iw)
      (code d r e id' ir ie) ⟨c,left _ _ _ ir ia ic,right _ _ _ ie ic iw⟩
  | 3 =>
    obtain_dep ⟨y,xy,read⟩ := tr.apply_l Z call x
    refine ⟨y,target (y := y) xy,rows.mono_l ?_⟩
    rintro i ⟨iv,code⟩ d a w id' ia iw
    obtain_dep ⟨r,_,ir⟩ := l.row_l iv
    obtain_dep ⟨e,_,ie⟩ := q.row_l iv
    exact ra_tm_build_l b.trans b.closed (p.mem_l id') (x.mem_l ia) (y.mem_l iw)
      (code d r e id' ir ie) (read i iv a w ia iw)
  | 4 =>
    obtain_dep ⟨y,xy,read⟩ := x.union_l Z law
    refine ⟨y,target (y := y) xy,(s.win.inter_l Z rows read).mono_l ?_⟩
    rintro i ⟨⟨iv,code⟩,un⟩ d a w id' ia iw
    obtain_dep ⟨r,_,ir⟩ := l.row_l iv
    obtain_dep ⟨e,_,ie⟩ := q.row_l iv
    exact ra_tm_build_l b.trans b.closed (p.mem_l id') (x.mem_l ia) (y.mem_l iw)
      (code d r e id' ir ie) (un a w ia iw)
  | _ + 5 => omega

theoremₛ Dj_tracks_d.run_l (tr : Dj_tracks_d η X Ξ r t.F t.B G S)
    (call : Dj_callable_d t G) (p x : V) :
    ∃ y : V, Ra_tm_d k t.U S p.val x.val y.val ∧ p.three_d x y (Ra_tm_d k X G) := by
  apply Dj_exec_d.read_l Z p x
  apply ra_tm_induction_l Z t.iso.transitive Run ?_ ?_ ?_ p.val p.inside_l
  · let U := t.U
    let W := s.W
    let ξ := s.ξ
    let F := t.F
    let B := t.B
    obtainₛ D,read := ⟪a ∈ U | Dj_exec_d(X,U,r,W,ξ,F,B,G,S,a)⟫
    exact ⟨D,read⟩
  · intro d du var f fw g gw y fd gy
    let a : V := ⟨f,d,fw,fd⟩
    let b : V := ⟨g,y,gw,gy⟩
    refine ⟨g,gw,y,gy,ra_tm_var_l (law.closed_l Z).1 du b.inside_l var,?_⟩
    have test := a.var_l Z law var
    refine Dj_at_seed_d.mono_l test ?_
    intro i row c z w ic iz iw
    obtain rfl := b.unique_l iz iw
    exact ra_tm_var_l (ja_value_closed_l K t.family.ordinal t.family.level).1 (a.mem_l ic) (b.mem_l iz) (row c ic)
  intro d a b _ _ _ ih jh n hn op f fw g gw y fd gy
  let v : V := ⟨f,d,fw,fd⟩
  let u : V := ⟨g,y,gw,gy⟩
  obtain_dep ⟨l,q,eq,eq',shape⟩ := v.op_l Z law op
  subst a b
  obtain_dep ⟨z,hit,rows⟩ := dj_exec_step_l Z law tr call v l q ih jh hn op shape u
  exact ⟨z.fn,z.member,z.val,z.out,hit,rows⟩

end YesMetaZFC.SetTheory.InnerModel
