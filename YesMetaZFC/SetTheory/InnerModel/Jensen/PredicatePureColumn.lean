import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureProgram
open scoped YesMetaZFC.Tactic.Slim

/-! # 把变化的自由输入读成固定理论的一列

固定参数 p=⟨r,i,s,⟨F,t⟩⟩。外层理论的输入 x 只用于更新 s 的第 i 槽。
内层理论可以随 x 改变参数，在同一列 t 上查询程序第 r 行。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}

variable (e : Extensional M) in
private set_predicate Rth_final_d / rth_final_m (x u v:11) in M using e :=
  ⟪Se_quad_d(u,v[0],v[1],v[2],v[3]) ∧ Se_quad_d(v[0],v[4],v[5],v[6],v[7]) ∧
    kpair0_sat_l(v[7],v[8],v[9]) ∧ Rth_arg_d(v[2],v[8],v[10],v[9]) ∧
    Se_write_d(v[6],v[5],x,v[10]) ∧ v[4] ∈ v[1] ∧ rd_entry0_sat_l(v[4],v[9],v[3])⟫

private theoremₛ rth_final_delta_l {d} (x u : Term d) (v : Fin 11 → Term d) :
    (rth_final_m x u v).IsDelta0 :=
  .conj (se_quad_delta_l ..) (.conj (se_quad_delta_l ..) (.conj (kpair0_delta_l ..)
    (.conj (rth_arg_delta_l ..) (.conj (se_write_delta_l ..) (.conj (.mem ..) (rd_entry0_delta_l ..))))))

def Rth_fetch_d (X x u : M.Domain) : Prop :=
  ∃ v : Fin 11 → M.Domain, (∀ j, M.mem (v j) X) ∧ Rth_final_d x u v

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 读回查询的固定公式不含程序、赋值或行号常量。 -/
theoremₛ rth_fetch_formula_l (tr : M.TransitiveSet X) (hs : Spred_d I c X A R) :
    ∃ φ : Formula 1 2, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
      ∀ η : Env (smdl_structure_l I (R := R) hs.1.2.1) 2, Formula.satisfies η φ ↔
        Rth_fetch_d X (η.bound 0).val (η.bound 1).val := by
  let N := smdl_structure_l I (R := R) hs.1.2.1
  let slot (i : Fin 11) : Term 13 := .bound ⟨i.val,by omega⟩
  let φ := rth_final_m (.bound 11) (.bound 12) slot
  have hd : φ.IsDelta0 := rth_final_delta_l ..
  have hc : φ.FreeClosed := by balance [rth_final_m_freeClosed, Eq.refl]
  refine ⟨rt_exists_m 11 (pr_base_m φ),
    ((Pr_sigma1_d.bounded (.pure hd)).rt_exists_l (n := 11)),
    ((rt_exists_closed_l _).mpr (pr_base_closed_l _ hc)),?_⟩
  intro ρ
  have read (v : Fin 11 → N.Domain) :
      Formula.satisfies (rt_push_d ρ 11 v) (pr_base_m φ) ↔
      Rth_final_d (ρ.bound 0).val (ρ.bound 1).val (fun i => (v i).val) := by
    have eq i : (slot i).eval (rt_push_d ρ 11 v) = v i := rt_push_new_l ρ v i
    rw [pr_base_sat_l I k hs tr _ _ hd]
    simp only [φ,rth_final_sat_l Z.1,pr_eval_l,eq]
    rfl
  rw [rt_exists_sat_l]
  exact ⟨fun ⟨v,h⟩ => ⟨_,fun j => (v j).property,(read v).mp h⟩,
    fun ⟨v,h,p⟩ => ⟨fun j => ⟨v j,h j⟩,(read _).mpr p⟩⟩

theoremₛ rth_fetch_query_l (hw : M.IsOmega ω) (tr : M.TransitiveSet X) (cl : Rd_closed_d X)
    (wx : M.MemberSubset ω X) (hs : Spred_d I c X A R) :
    ∃ t, M.mem t X ∧ Rth_query_d k ω c X t (Rth_fetch_d X) := by
  haveₛ⟨φ,pr,hc,read⟩ := rth_fetch_formula_l Z tr hs
  exact rth_query_l Z hw tr cl wx hs pr hc read

theoremₛ rth_fetch_iff_l (tr)
    (px : M.mem p X) (bx : M.mem b X) (qx : M.mem q X) (tx : M.mem T X)
    (tag : Rd_quad_d u p b q T) (arg : Rd_quad_d p r i s z) (key : KPair_d M z F t) :
    Rth_fetch_d X x u ↔ M.mem r b ∧ Rd_entry_d r t T ∧
      ∃ y, M.mem y X ∧ Rth_arg_d q F y t ∧ Se_write_d s i x y := by
  constructor
  · rintro ⟨v,vx,code,a,h,hit,write,rb,yes⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (se_quad_l.mp code).unique_l tag
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (se_quad_l.mp a).unique_l arg
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M h key
    exact ⟨rb,yes,_,vx 10,hit,write⟩
  · rintro ⟨rb,yes,y,yx,hit,write⟩
    obtain ⟨rx,ix,sx,zx⟩ := arg.mem_l tr px
    obtain ⟨fx,tX⟩ := key.mem_l M tr zx
    let v : Fin 11 → {a // M.mem a X} := fun j => [⟨p,px⟩,⟨b,bx⟩,⟨q,qx⟩,⟨T,tx⟩,⟨r,rx⟩,
      ⟨i,ix⟩,⟨s,sx⟩,⟨z,zx⟩,⟨F,fx⟩,⟨t,tX⟩,⟨y,yx⟩].get j
    exact ⟨_,fun j => (v j).property,se_quad_l.mpr tag,se_quad_l.mpr arg,key,hit,write,rb,yes⟩

variable {E : M.Domain}
def Rth_explain_d (X D ρ p x : M.Domain) : Prop :=
  ∃ b, M.mem b ρ ∧ ∃ q, M.mem q X ∧ ∃ T, M.mem T X ∧ Rth_at_d D b q T ∧
    ∃ u, Rd_quad_d u p b q T ∧ Rth_fetch_d X x u

/-- 先取得固定参数，再任意改变输入。只用内层 ω 处的整表。 -/
theoremₛ Rth_correct_d.explain_l (hw : M.IsOmega ω) (ot : M.IsOrdinal θ)
    (tr : M.TransitiveSet X) (cl : Rd_closed_d X) (tx : M.MemberSubset θ X)
    (prev : Rth_project_d θ X D ρ) (wr : M.mem ω ρ) (good : Rth_correct_d k X R θ E F m t n D)
    (fx : M.mem F X) (tc : M.mem t X) (mw : M.mem m ω) (rm : M.mem r m) (rn : M.MemberSubset r n)
    (dw : M.mem δ ω) (space : M.IsFunctionSpace I E δ X) (se : M.mem s E) (ib : M.mem i δ) :
    ∃ p, M.mem p X ∧ ∀ x, M.mem x X → (Rth_explain_d X D ρ p x ↔
      ∃ y, Senv_update_d I s i x y ∧ Ssat_d I X R E F m r y) := by
  have rt := prev.sub_l ot
  have wt := rt ω wr
  have wx : M.MemberSubset ω X := fun i iw => tx i (ot.transitive ω wt i iw)
  have rx : M.MemberSubset ρ X := fun a ar => tx a (rt _ ar)
  have rw' := (hw.isOrdinal k).transitive m mw r rm
  have iw := (hw.isOrdinal k).transitive δ dw i ib
  have fn := (space s).mp se
  haveₛ sx := rd_finite_seq_mem_l via []
  haveₛ⟨z,zx,key⟩ := cl.pair_l k fx tc
  haveₛ⟨p,arg⟩ := rd_quad_exists_l k r i s z
  have px := arg.closed_l k cl (wx _ rw') (wx _ iw) sx zx
  refine ⟨p,px,?_⟩
  intro x xx
  constructor
  · rintro ⟨b,br,q,qX,T,Tx,hit,u,tag,h⟩
    haveₛ⟨rb,yes,y,_,par,write⟩ := (rth_fetch_iff_l tr px (rx b br) qX Tx tag arg key).mp h
    have up := (se_write_l k fn.1.1).mp write
    have ye := (space y).mpr (up.function_l I fn ib xx)
    exact ⟨y,up,(good r rm rn y ye q qX par b (rt b br) rb T hit).mp yes⟩
  · rintro ⟨y,up,yes⟩
    haveₛ yf := up.function_l via [xx]
    have yx := rd_finite_seq_mem_l Z hw cl tc dw yf
    haveₛ⟨q,qX,par⟩ := rth_arg_l k cl fx yx tc
    haveₛ⟨T,Tx,hit⟩ := prev.2 ω wr q qX
    haveₛ⟨u,tag⟩ := rd_quad_exists_l k p ω q T
    have val := (good r rm rn y ((space y).mpr yf) q qX par ω wt rw' T hit).mpr yes
    exact ⟨ω,wr,q,qX,T,Tx,hit,u,tag,(rth_fetch_iff_l tr px (tx _ wt) qX Tx tag arg key).mpr
      ⟨rw',val,y,yx,par,(se_write_l k fn.1.1).mpr up⟩⟩

/-- 外层有 κ 处的表时，把上述求值取成一个集合。 -/
theoremₛ rth_fetch_column_l (hw : M.IsOmega ω) (tr : M.TransitiveSet X)
    (cl : Rd_closed_d X) (wx : M.MemberSubset ω X) (hs : Spred_d I c X A R)
    (ok : M.IsOrdinal κ) (kx : M.MemberSubset κ X) (rx : M.MemberSubset ρ X)
    (next : Rth_next_d k ω c X θ D ρ G) (full : Rth_full_d X G κ) (px : M.mem p X) :
    ∃ W, M.mem W X ∧ ∀ x, M.mem x W ↔ M.mem x κ ∧ Rth_explain_d X D ρ p x := by
  haveₛ⟨v,vx,query⟩ := rth_fetch_query_l via []
  haveₛ⟨Q,qx,tab⟩ := full p px
  haveₛ⟨W,wX,cut⟩ := cl.exists_l k .fiber qx vx qx
  exact ⟨W,wX,fun x => (cut x).trans (query.next_l cl rx next tab ok kx)⟩

end YesMetaZFC.SetTheory.InnerModel
