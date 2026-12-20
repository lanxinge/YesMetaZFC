import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestMonotone

/-! # 在当前等级调用较低等级的程序

原始操作在本级直接可用。统一求值允许连程序码也随输入而变，需要再高一级。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A X L n m G H S T F : M.Domain}

variable (l : M.Models KP) in
set_predicate Ra_program_d / ra_program_m (X S F) in M using l,l.1 :=
  ⟪∃ p ∈ X, ∀ x y, rd_entry0_sat_l(x,y,F) → Ra_tm_d(X,S,p,x,y)⟫

theoremₛ Ra_extend_tm_d.program_l {l : M.Models KP} (sub : Ra_extend_tm_d l X G S)
    (term : Ra_program_d l X G F) : Ra_program_d l X S F := by
  obtain_dep ⟨p,px,read⟩ := term
  obtain_dep ⟨q,qx,copy⟩ := sub p px
  exact ⟨q,qx,fun x y xy => copy x y (read x y xy)⟩

theoremₛ ra_call_program_l (k : M.Models KP) (t : Ra_base_d X)
    (fn : M.IsSetFunctionFromTo (kp_pair_l k) G X X) : Ra_program_d k X G G := by
  obtain_dep ⟨p,px,var⟩ := t.var_l k
  obtain_dep ⟨q,qx,call⟩ := t.call_l k px
  exact ⟨q,qx,fun _ _ xy => call (var (fn.input_mem_of_pairMember xy)) (fn.output_mem_of_pairMember xy) xy⟩

theoremₛ Ra_jump_d.evaluator_l {k : M.Models KP} (t : Ra_base_d X)
    (fn : M.IsSetFunctionFromTo (kp_pair_l k) H X X) (jump : Ra_jump_d k X L H S) :
    Ra_program_d k X S H := by
  obtain_dep ⟨id,ix,var⟩ := t.var_l k
  obtain_dep ⟨p,px,call⟩ := t.dispatch_l k 0 ix
  obtain_dep ⟨q,qx,un⟩ := t.union_l k px
  refine ⟨q,qx,?_⟩
  intro x y xy
  have xx := fn.input_mem_of_pairMember xy
  obtain_dep ⟨z,zx,tag⟩ := t.closed.tag_l k 0 xx
  obtain_dep ⟨o,ox,zo⟩ := jump.1.2.2 z zx
  have single := (jump.eval_l xx tag zo).success_l (fun _ _ _ _ => fn.1.2 _ _ _)
    (fn.output_mem_of_pairMember xy) xy
  exact un (call (var xx) tag ox zo) (ra_unwrap_l single)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
variable (hw : M.IsOmega ω) (t : Ra_base_d X)
  (g : Ra_grade_d k ω A X L n G H) (s : Ra_grade_d k ω A X L m S T)
include hw t g s

theoremₛ Ra_grade_d.operation_l (nm : M.MemberSubset n m) : Ra_program_d k X S G :=
  (g.extend_l Z t hw s nm).program_l (ra_call_program_l k t g.functions_l.1)

/-- 严格较低的等级允许动态程序调用。 -/
theoremₛ Ra_grade_d.evaluator_l (nm : M.mem n m) : Ra_program_d k X S H := by
  apply hw.induction (fun i => ∀ P Q, Ra_grade_d k ω A X L i P Q →
    M.mem n i → Ra_program_d k X P H) ?_ ?_ ?_ m s.unfold_l.1 S T s nm
  · obtainₛ D,read := ⟪i ∈ ω | ∀ P Q, Ra_grade_d(ω,A,X,L,i,P,Q) → n ∈ i → Ra_program_d(X,P,H)⟫
    exact ⟨D,read⟩
  · exact fun e empty _ _ _ ne => (empty n ne).elim
  intro i _ ih j ij P Q a nj
  obtain_dep ⟨U,V,prev,jump⟩ := a.prev_l hw ij
  rcases (ij n).mp nj with ni | eq
  · exact (jump.extend_l Z t prev.functions_l.1 prev.unfold_l.2.1).program_l (ih U V prev ni)
  · obtain rfl := Z.1.eq_of_same_members n i eq
    obtain ⟨rfl,rfl⟩ := g.unique_l Z hw t.trans t.closed prev
    exact jump.evaluator_l t g.functions_l.2

end YesMetaZFC.SetTheory.InnerModel
