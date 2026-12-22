import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureProgram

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

theoremₛ rth_fetch_query_l (hw : M.IsOmega ω) (tr : M.TransitiveSet X) (cl : Rd_closed_d X)
    (wx : M.MemberSubset ω X) (hs : Spred_d I c X A R) :
    ∃ t, M.mem t X ∧ Rth_query_d k ω c X t (Rth_fetch_d X) := by
  let N := smdl_structure_l I (R := R) hs.1.2.1
  let slot (i : Fin 11) : Term 13 := .bound ⟨i.val,by omega⟩
  let φ := rth_final_m (.bound 11) (.bound 12) slot
  have hd : φ.IsDelta0 := rth_final_delta_l ..
  have hc : φ.FreeClosed := by balance [rth_final_m_freeClosed, Eq.refl]
  refine rth_query_l Z hw tr cl wx hs (φ := rt_exists_m 11 (pr_base_m φ))
    ((Pr_sigma1_d.bounded (.pure hd)).rt_exists_l (n := 11))
    ((rt_exists_closed_l _).mpr (pr_base_closed_l _ hc)) ?_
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

theoremₛ rth_fetch_iff_l (tr : M.TransitiveSet X)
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
/-- 外层只需 κ 处的一张完整表。内层只用 ω 处的表构造正向见证。 -/
theoremₛ Rth_correct_d.column_l (hw : M.IsOmega ω) (ot : M.IsOrdinal θ)
    (tr : M.TransitiveSet X) (cl : Rd_closed_d X) (tx : M.MemberSubset θ X)
    (hs : Spred_d I c X A R) (kt : M.mem κ θ)
    (prev : Rth_project_d θ X D ρ) (wr : M.mem ω ρ) (next : Rth_next_d k ω c X θ D ρ G)
    (full : Rth_full_d X G κ) (good : Rth_correct_d k X R θ E F m t n D)
    (fx : M.mem F X) (tc : M.mem t X) (mw : M.mem m ω) (rm : M.mem r m) (rn : M.MemberSubset r n)
    (dw : M.mem δ ω) (space : M.IsFunctionSpace I E δ X) (se : M.mem s E) (ib : M.mem i δ) :
    ∃ W, M.mem W X ∧ ∀ x, M.mem x W ↔ M.mem x κ ∧
      ∃ y, Senv_update_d I s i x y ∧ Ssat_d I X R E F m r y := by
  have rt := prev.sub_l ot
  have wt := rt ω wr
  have wx : M.MemberSubset ω X := fun i iw => tx i (ot.transitive ω wt i iw)
  have rx : M.MemberSubset ρ X := fun a ar => tx a (rt _ ar)
  have kx : M.MemberSubset κ X := fun x xk => tx x (ot.transitive κ kt x xk)
  have rw' := (hw.isOrdinal k).transitive m mw r rm
  have iw := (hw.isOrdinal k).transitive δ dw i ib
  have fn := (space s).mp se
  have sx := rd_finite_seq_mem_l Z hw cl tc dw fn
  obtain_dep ⟨z,zx,key⟩ := cl.pair_l k fx tc
  obtain_dep ⟨p,arg⟩ := rd_quad_exists_l k r i s z
  have px := arg.closed_l k cl (wx _ rw') (wx _ iw) sx zx
  obtain_dep ⟨v,vx,query⟩ := rth_fetch_query_l Z hw tr cl wx hs
  obtain_dep ⟨Q,qx,tab⟩ := full p px
  obtain_dep ⟨W,wX,cut⟩ := cl.exists_l k .fiber qx vx qx
  refine ⟨W,wX,fun x => (cut x).trans ((query.next_l cl rx next tab (ot.mem kt) kx).trans
    (and_congr_right fun xk => ?_))⟩
  constructor
  · rintro ⟨b,br,q,qX,T,Tx,hit,u,tag,h⟩
    obtain_dep ⟨rb,yes,y,_,par,write⟩ := (rth_fetch_iff_l tr px (rx b br) qX Tx tag arg key).mp h
    have up := (se_write_l k fn.1.1).mp write
    have ye := (space y).mpr (up.function_l I fn ib (kx x xk))
    exact ⟨y,up,(good r rm rn y ye q qX par b (rt b br) rb T hit).mp yes⟩
  · rintro ⟨y,up,yes⟩
    have yf := up.function_l I fn ib (kx x xk)
    have yx := rd_finite_seq_mem_l Z hw cl tc dw yf
    obtain_dep ⟨q,qX,par⟩ := rth_arg_l k cl fx yx tc
    obtain_dep ⟨T,Tx,hit⟩ := prev.2 ω wr q qX
    obtain_dep ⟨u,tag⟩ := rd_quad_exists_l k p ω q T
    have val := (good r rm rn y ((space y).mpr yf) q qX par ω wt rw' T hit).mpr yes
    exact ⟨ω,wr,q,qX,T,Tx,hit,u,tag,(rth_fetch_iff_l tr px (tx _ wt) qX Tx tag arg key).mpr
      ⟨rw',val,y,yx,par,(se_write_l k fn.1.1).mpr up⟩⟩

end YesMetaZFC.SetTheory.InnerModel
