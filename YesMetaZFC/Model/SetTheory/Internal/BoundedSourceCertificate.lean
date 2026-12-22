import YesMetaZFC.Model.SetTheory.Internal.SigmaOneRootsBounded
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordBounded

/-! # 固定源码的有界语法核验

在任一包含程序的传递集里读出所用的行号、操作数和局部变量。
比较证书只检查程序的指令及引用关系，无须在该集合中求值待查公式。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (k : M.Models KP)
local_alias "I" => kp_pair_l k

theoremₛ rb_conj_delta_l {n d} {φ : Fin d → Formula 1 n} (h : ∀ i, (φ i).IsDelta0) :
    (rb_conj_m φ).IsDelta0 := by
  induction d with
  | zero => exact .truth
  | succ d ih => exact .conj (h 0) (ih fun j => h j.succ)

def Sb_check_d {n} (U F : Term n) (P : Env M n → Prop) : Prop :=
  ∃ φ : Formula 1 n, φ.FreeClosed ∧ φ.IsDelta0 ∧ ∀ ρ : Env M n,
    M.TransitiveSet (U.eval ρ) → M.mem (F.eval ρ) (U.eval ρ) → (Formula.satisfies ρ φ ↔ P ρ)

variable {n d : Nat} (U F r : Term n) (v : Fin d → Term n)
  (cu : U.freeSupport = []) (cf : F.freeSupport = []) (cr : r.freeSupport = [])
  (cv : ∀ j, (v j).freeSupport = [])
include cu cf cr

private theoremₛ sb_check_top_l :
    Sb_check_d U F (fun ρ : Env M n => ∃ i, Sb_at_d I 1 (F.eval ρ) (r.eval ρ) i i) := by
  let φ := sb_at0_m 1 U.weaken F.weaken r.weaken .newest .newest
  have closed : φ.FreeClosed := sb_at0_m_freeClosed 1 _ _ _ _ _
    (by simpa using cu) (by simpa using cf) (by simpa using cr) rfl rfl
  refine ⟨Formula.existsMem U φ,⟨⟨rfl,by simpa using cu⟩,closed⟩,.existsMem _ (sb_at0_delta_l ..),?_⟩
  intro ρ tr fu
  simp only [φ,Formula.satisfies_existsMem_iff,sb_at0_sat_l k 1,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest,sb_at0_read_l tr fu]
  exact ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨i,(sb_at_vars_mem_l tr fu h).1,h⟩⟩

private theoremₛ sb_check_neg_l {p : Sb_src d}
    (g : Sb_check_d U.weaken F.weaken (fun ρ : Env M (n+1) =>
      Sb_code_d I (F.weaken.eval ρ) p (fun j => (v j).weaken.eval ρ) (ρ.bound 0))) :
    Sb_check_d U F (fun ρ : Env M n => ∃ i, Sb_at_d I 2 (F.eval ρ) (r.eval ρ) i i ∧
      Sb_code_d I (F.eval ρ) p (fun j => (v j).eval ρ) i) := by
  obtain_dep ⟨ψ,cψ,dψ,read⟩ := g
  let φ := sb_at0_m 2 U.weaken F.weaken r.weaken .newest .newest
  have closed : φ.FreeClosed := sb_at0_m_freeClosed 2 _ _ _ _ _
    (by simpa using cu) (by simpa using cf) (by simpa using cr) rfl rfl
  refine ⟨Formula.existsMem U (.conj φ ψ),⟨⟨rfl,by simpa using cu⟩,closed,cψ⟩,
    .existsMem _ (.conj (sb_at0_delta_l ..) dψ),?_⟩
  intro ρ tr fu
  have test x := read (ρ.push x) (by simpa using tr) (by simpa using fu)
  simp only [φ,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,sb_at0_sat_l k 2,
    Definitional.Term.eval_weaken,Definitional.Term.eval_newest,sb_at0_read_l tr fu,test]
  exact ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨i,(sb_at_vars_mem_l tr fu h.1).1,h⟩⟩

include cv in
theoremₛ sb_code_check_l (p : Sb_src d) : Sb_check_d U F (fun ρ : Env M n =>
    Sb_code_d I (F.eval ρ) p (fun j => (v j).eval ρ) (r.eval ρ)) := by
  induction p generalizing n with
  | top => exact sb_check_top_l k U F r cu cf cr
  | eq i j =>
    refine ⟨sb_at0_m 1 U F r (v i) (v j),
      sb_at0_m_freeClosed 1 _ _ _ _ _ cu cf cr (cv _) (cv _),sb_at0_delta_l ..,?_⟩
    exact fun ρ tr fu => (sb_at0_sat_l k 1 ρ U F r (v i) (v j)).trans (sb_at0_read_l tr fu)
  | mem i j =>
    refine ⟨sb_guard0_m U F r (v i) (v j),
      sb_guard0_m_freeClosed _ _ _ _ _ cu cf cr (cv _) (cv _),sb_guard0_delta_l ..,?_⟩
    exact fun ρ tr fu => (sb_guard0_sat_l k ρ U F r (v i) (v j)).trans (sb_guard0_read_l tr fu)
  | pred i =>
    refine ⟨sb_at0_m 0 U F r (v i) (v i),
      sb_at0_m_freeClosed 0 _ _ _ _ _ cu cf cr (cv _) (cv _),sb_at0_delta_l ..,?_⟩
    exact fun ρ tr fu => (sb_at0_sat_l k 0 ρ U F r (v i) (v i)).trans (sb_at0_read_l tr fu)
  | neg p ih =>
    exact sb_check_neg_l k U F r v cu cf cr (p := p)
      (ih U.weaken F.weaken .newest (fun j => (v j).weaken)
        (by simpa using cu) (by simpa using cf) rfl (fun j => by simpa using cv j))
  | nor p q ih jh =>
    let a := (Term.newest : Term (n+1)).weaken
    let w := fun j => (v j).weaken.weaken
    have u0 : U.weaken.weaken.freeSupport = [] := by simpa using cu
    have f0 : F.weaken.weaken.freeSupport = [] := by simpa using cf
    have w0 j : (w j).freeSupport = [] := by simpa [w] using cv j
    obtain_dep ⟨φ,hφ,dφ,left⟩ := ih U.weaken.weaken F.weaken.weaken a w u0 f0 rfl w0
    obtain_dep ⟨ψ,hψ,dψ,right⟩ := jh U.weaken.weaken F.weaken.weaken .newest w u0 f0 rfl w0
    let test := sb_at0_m 2 U.weaken.weaken F.weaken.weaken r.weaken.weaken a .newest
    have closed : test.FreeClosed := sb_at0_m_freeClosed 2 _ _ _ _ _ u0 f0 (by simpa using cr) rfl rfl
    refine ⟨Formula.existsMem U (Formula.existsMem U.weaken (.conj test (.conj φ ψ))),
      ⟨⟨rfl,by simpa using cu⟩,⟨rfl,u0⟩,closed,hφ,hψ⟩,
      .existsMem _ (.existsMem _ (.conj (sb_at0_delta_l ..) (.conj dφ dψ))),?_⟩
    intro ρ tr fu
    have l x y := left ((ρ.push x).push y) (by simpa using tr) (by simpa using fu)
    have h x y := right ((ρ.push x).push y) (by simpa using tr) (by simpa using fu)
    simp only [Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,test,sb_at0_sat_l k 2,
      Definitional.Term.eval_weaken,Definitional.Term.eval_newest,l,h,w,a,sb_at0_read_l tr fu]
    refine ⟨fun ⟨x,_,y,_,op,hx,hy⟩ => ⟨x,y,op,hx,hy⟩,?_⟩
    rintro ⟨x,y,op,hx,hy⟩
    balance via [sb_at_vars_mem_l tr fu op]
  | @ex d i p ih =>
    let a := (Term.newest : Term (n+1)).weaken
    let w := fun j => (v j).weaken.weaken
    have u0 : U.weaken.weaken.freeSupport = [] := by simpa using cu
    have f0 : F.weaken.weaken.freeSupport = [] := by simpa using cf
    have w0 j : (w j).freeSupport = [] := by simpa [w] using cv j
    let fresh : Fin d → Formula 1 (n+2) := fun j => .neg (Formula.extensionalEq (w j) a)
    have cfresh : (rb_conj_m fresh).FreeClosed :=
      (rb_conj_closed_l _).mpr fun j => (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨w0 j,rfl⟩
    obtain_dep ⟨φ,hφ,dφ,read⟩ := ih U.weaken.weaken F.weaken.weaken .newest (Fin.cases a w) u0 f0 rfl
      (Fin.cases rfl w0)
    let test := sb_bex0_m U.weaken.weaken F.weaken.weaken r.weaken.weaken a (w i) .newest
    have closed : test.FreeClosed := sb_bex0_m_freeClosed _ _ _ _ _ _ u0 f0 (by simpa using cr) rfl (w0 i) rfl
    refine ⟨Formula.existsMem U (Formula.existsMem U.weaken (.conj (rb_conj_m fresh) (.conj test φ))),
      ⟨⟨rfl,by simpa using cu⟩,⟨rfl,u0⟩,cfresh,closed,hφ⟩,
      .existsMem _ (.existsMem _ (.conj (rb_conj_delta_l (fun _ => .neg (.atom ..)))
        (.conj (sb_bex0_delta_l ..) dφ))),?_⟩
    intro ρ tr fu
    have val x y : Formula.satisfies ((ρ.push x).push y) φ ↔
        Sb_code_d I (F.eval ρ) p (Fin.cases x (fun j => (v j).eval ρ)) y := by
      have eq : (fun j => ((Fin.cases a w : Fin (d+1) → Term (n+2)) j).eval ((ρ.push x).push y)) =
          (Fin.cases x (fun j => (v j).eval ρ) : Fin (d+1) → M.Domain) := by
        funext j
        refine Fin.cases rfl (fun i => ?_) j
        simp only [Fin.cases_succ,w,Definitional.Term.eval_weaken]
      simpa only [eq,Definitional.Term.eval_weaken,Definitional.Term.eval_newest] using
        read ((ρ.push x).push y) (by simpa using tr) (by simpa using fu)
    simp only [Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,test,sb_bex0_sat_l k,
      Definitional.Term.eval_weaken,Definitional.Term.eval_newest,val,w,a,sb_bex0_read_l tr fu,
      rb_conj_sat_l,fresh,Formula.satisfies_neg_iff,Formula.satisfies_extensionalEq_iff_eq k.1]
    refine ⟨fun ⟨x,_,y,_,ne,op,h⟩ => ⟨x,y,ne,op,h⟩,?_⟩
    rintro ⟨x,y,ne,op,h⟩
    have ⟨_,_,at',_⟩ := op.2.2
    have xu := (sb_at_vars_mem_l tr fu at').1
    have ru := at'.row_mem_l tr fu
    exact ⟨x,xu,y,tr _ ru _ op.2.1,ne,op,h⟩

end YesMetaZFC.SetTheory.Internal
