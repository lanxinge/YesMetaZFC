import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestRudimentary

/-! # 单点生成时的基本运算

若 C 含有原壳 A，对配对和统一求值封闭，则 C 已经对基本运算封闭。
关键是将全部新实参放进默认输入，公式码和有限赋值仍在旧壳 A 中。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω d U W Y P A C : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (t : Ra_measured_m k ω d U W Y P)
  (cl : Rd_closed_d A) (wa : M.MemberSubset ω A) (ac : M.MemberSubset A C)
  (cw : M.MemberSubset C W)
  (pair : ∀ ⦃x y⦄, M.mem x C → M.mem y C → ∃ p, M.mem p C ∧ KPair_d M p x y)
  (eval : ∀ ⦃x y⦄, M.mem x C → Rd_entry_d x y t.H → M.mem y C)
include t cl wa ac cw pair eval

/-- 输入 q 可为新点与旧参数的任意配对。 -/
theoremₛ Ra_measured_m.rud_l : Rd_closed_d C := by
  have base := t.base_l Z
  have hw := t.omega
  have aw : M.MemberSubset A W := fun x xa => cw x (ac x xa)
  have run {q p y} (pc : M.mem p C) (qc : M.mem q C) (v : Ra_tm_d k W t.G p q y) : M.mem y C := by
    obtain_dep ⟨r,rc,tag⟩ := pair pc qc
    exact eval rc (t.base.unfold_l.2.1.entry_l Z base t.base.functions_l.1 tag v)
  intro o x y z xc yc zc w val
  obtain_dep ⟨l,lc,yz⟩ := pair yc zc
  obtain_dep ⟨q,qc,xl⟩ := pair xc lc
  have code : Rd_triple_d q x y z := ⟨l,yz,xl⟩
  have ww := base.closed o x y z (cw x xc) (cw y yc) (cw z zc) w val
  obtain_dep ⟨φ,pr,closed,spec⟩ := ra_rud_query_l Z t.old t.layer t.model o
  obtain_dep ⟨a,m,F,r,v,ha,num,compile⟩ := pr_s1_code_l I Z hw pr closed
  have aa := rd_sformula_mem_l Z hw cl wa ha.1
  have iw := num_mem_l Z.1 hw (num 0)
  have ia := wa (v 0) iw
  obtainₛ s,fn,_ := ⟪(v 1) ↦ (v 0)⟫ using I via ia
  have sa := rd_finite_seq_mem_l Z hw cl ia (num_mem_l Z.1 hw (num 1)) fn
  let N := smdl_structure_l I (R := t.R) t.model.1.2.1
  let ρ : Env N 1 := ⟨fun _ => ⟨q,cw q qc⟩,fun _ => ⟨q,cw q qc⟩⟩
  have read (j : N.Domain) : Ssk_wit_d I ω t.c W q a (v 0) s j.val ↔ Rd_fun_d o x y z j.val := by
    refine (compile.default_read_l Z hw t.model base.trans (cw q qc) ha.1 num (num 1)
      (fn.mono_target_l I aw) ρ (fun j : Fin 0 => j.elim0) rfl j).trans ((spec _).trans ?_)
    exact ⟨fun ⟨_,_,_,u,h⟩ => by obtain ⟨rfl,rfl,rfl⟩ := code.unique_l u; exact h,
      fun h => ⟨x,y,z,code,h⟩⟩
  let σ : Env N 4 := ⟨fun j => [⟨q,cw q qc⟩,⟨a,aw a aa⟩,⟨v 0,aw _ ia⟩,⟨s,aw s sa⟩].get j,
    fun _ => ⟨q,cw q qc⟩⟩
  have sk := ja_skw_l Z hw t.old t.layer t.model (fun _ _ => Iff.rfl) σ ha iw
  obtain_dep ⟨j,hj,_⟩ := sk.2 ⟨⟨w,ww⟩,(read ⟨w,ww⟩).mpr val⟩
  have eq := rd_fun_unique_l Z.1 ((read j).mp (sk.1 j hj)) val
  have good := (pr_skw_read_l Z t.old t.layer t.rank t.order t.model
    (fun _ _ => Iff.rfl) (σ.push j)).mp hj
  obtain_dep ⟨b,ba,is'⟩ := cl.pair_l k ia sa
  obtain_dep ⟨p,pa,ab⟩ := cl.pair_l k aa ba
  obtain_dep ⟨u,uc,qp⟩ := pair qc (ac _ pa)
  have pack : Rd_quad_d u q a (v 0) s := ⟨b,is',p,ab,qp⟩
  obtain_dep ⟨g,gw,ug⟩ := t.base.functions_l.1.2.2 u (cw u uc)
  have ans := (t.base.zero_l t.zero).decode_l base.trans pack ug
  have single := ans.success_l (fun _ _ _ _ h l => h.unique_l l (t.well_l Z)) j.property good
  obtain_dep ⟨h,ha',call⟩ := cl.sop_l k 3 ia ia
  obtain_dep ⟨f,fa,un⟩ := cl.sop_l k 4 ia ia
  have gc := run (ac _ ha') uc (ra_tm_build_l base.trans base.closed (aw _ ha') (cw _ uc) gw call ug)
  exact eq ▸ run (ac _ fa) gc (ra_tm_build_l base.trans base.closed (aw _ fa) gw j.property un
    (ra_unwrap_l single))

end YesMetaZFC.SetTheory.InnerModel
