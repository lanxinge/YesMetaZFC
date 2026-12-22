import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureQuery
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstNameAtoms
import YesMetaZFC.Model.SetTheory.Internal.BoundedUpdate

/-! # 对内部程序逐行查上一份纯理论

一次计算携带程序 F、赋值 s 和固定列号 t。零标记包 p=⟨0,F,s,t⟩ 是原参数。
上一份理论作证时矩阵的参数为 ⟨p,b,q,T⟩，首坐标 p 非空，故两种包不会混淆。
或非在同一张 T 中核对两次阴性，存在量词只把一个槽的值换成见证。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}

variable (e : Extensional M) in
set_predicate Rth_arg_d / rth_arg_m (p F s t) in M using e :=
  ⟪∃ v ∈ p, ∃ z ∈ v, num0_sat_l[0] (z) ∧ Se_quad_d(p,z,F,s,t)⟫

theoremₛ rth_arg_delta_l {d} (p F s t : Term d) : (rth_arg_m p F s t).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (num0_delta_l ..) (se_quad_delta_l ..)))

theoremₛ Rth_arg_d.unique_l (h : Rth_arg_d p F s t) (g : Rth_arg_d p G u v) :
    F = G ∧ s = u ∧ t = v := by
  obtain_dep ⟨_,_,_,_,_,tag⟩ := h
  obtain_dep ⟨_,_,_,_,_,code⟩ := g
  exact ((se_quad_l.mp tag).unique_l (se_quad_l.mp code)).2

theoremₛ Rth_arg_d.mem_l (h : Rth_arg_d p F s t) (tr : M.TransitiveSet X) (px : M.mem p X) :
    M.mem F X ∧ M.mem s X ∧ M.mem t X := by
  obtain_dep ⟨_,_,_,_,_,tag⟩ := h
  exact ((se_quad_l.mp tag).mem_l tr px).2

theoremₛ Rth_arg_d.nonempty_l (h : Rth_arg_d p F s t) : ∃ x, M.mem x p := by
  balance via [h]

theoremₛ Rth_arg_d.separate_l (h : Rth_arg_d p F s t) (g : Rth_arg_d q G u v) :
    ¬ Se_key_d p q := by
  obtain_dep ⟨_,_,e,_,zero,tag⟩ := h
  obtain_dep ⟨_,_,_,_,pair⟩ := se_quad_l.mp tag
  intro key
  obtain rfl := (se_key_l pair).mp key
  obtain_dep ⟨x,xq⟩ := g.nonempty_l
  exact zero x xq

theoremₛ rth_arg_l (l : M.Models KP) (cl : Rd_closed_d X) (fx : M.mem F X)
    (sx : M.mem s X) (tx : M.mem t X) : ∃ p, M.mem p X ∧ Rth_arg_d p F s t := by
  obtain_dep ⟨e,ex,empty⟩ := cl.numeral_l l fx 0
  obtain_dep ⟨u,ux,st⟩ := cl.pair_l l sx tx
  obtain_dep ⟨v,vx,fu⟩ := cl.pair_l l fx ux
  obtain_dep ⟨p,px,ev⟩ := cl.pair_l l ex vx
  obtain_dep ⟨w,wp,ew⟩ := (kpair_union_l M ev e).mpr (.inl rfl)
  exact ⟨p,px,w,wp,e,ew,empty,se_quad_l.mpr ⟨u,st,v,fu,ev⟩⟩

/- 见证的十二个槽依次为 p,F,s,t,w,i,j,x,y,b,q,T。
   w 是原程序第 r 行的指令，i,j 为操作数。 -/
variable (e : Extensional M) in
set_predicate Rth_head_d / rth_head_m (r u v:12) in M using e :=
  ⟪Rth_arg_d(v[0],v[1],v[2],v[3]) ∧
    (Formula.satisfies_extensionalEq_iff_eq(u,v[0]) ∨ Se_key_d(u,v[0])) ∧ rd_entry0_sat_l(r,v[4],v[1])⟫

variable (l : M.Models KP) in
set_predicate Rth_rel_d / rth_rel_m (v:12) in M using l,l.1 :=
  ⟪sop0_sat_l[0] (v[4],v[5],v[6]) ∧ rd_entry0_sat_l(v[5],v[7],v[2]) ∧ rd_entry0_sat_l(v[6],v[8],v[2])⟫

variable (l : M.Models KP) in
set_predicate Rth_rest_d / rth_rest_m (u v:12) in M using l,l.1 :=
  ⟪(sop0_sat_l[1] (v[4],v[5],v[6]) ∧ rd_entry0_sat_l(v[5],v[7],v[2]) ∧ rd_entry0_sat_l(v[6],v[7],v[2])) ∨
    (Se_quad_d(u,v[0],v[9],v[10],v[11]) ∧ v[6] ∈ v[9] ∧
      ((sop0_sat_l[2] (v[4],v[5],v[6]) ∧ Formula.satisfies_extensionalEq_iff_eq(v[10],v[0]) ∧
        v[5] ∈ v[9] ∧ ¬ (rd_entry0_sat_l(v[5],v[3],v[11]) ∨ rd_entry0_sat_l(v[6],v[3],v[11]))) ∨
       (sop0_sat_l[3] (v[4],v[5],v[6]) ∧ Rth_arg_d(v[10],v[1],v[8],v[3]) ∧
        Se_write_d(v[2],v[5],v[7],v[8]) ∧ rd_entry0_sat_l(v[6],v[3],v[11]))))⟫

theoremₛ rth_head_delta_l {d} (r u : Term d) (v : Fin 12 → Term d) : (rth_head_m r u v).IsDelta0 :=
  .conj (rth_arg_delta_l ..) (.conj (.disj (.atom ..) (se_key_delta_l ..)) (rd_entry0_delta_l ..))

theoremₛ rth_rel_delta_l {d} (v : Fin 12 → Term d) : (rth_rel_m v).IsDelta0 :=
  .conj (sop0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))

theoremₛ rth_rest_delta_l {d} (u : Term d) (v : Fin 12 → Term d) : (rth_rest_m u v).IsDelta0 :=
  .disj (.conj (sop0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))
    (.conj (se_quad_delta_l ..) (.conj (.mem ..) (.disj
      (.conj (sop0_delta_l ..) (.conj (.atom ..) (.conj (.mem ..)
        (.neg (.disj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))
      (.conj (sop0_delta_l ..) (.conj (rth_arg_delta_l ..)
        (.conj (se_write_delta_l ..) (rd_entry0_delta_l ..)))))))

def Rth_eval_d (l : M.Models KP) (X R r u : M.Domain) : Prop :=
  ∃ v : Fin 12 → M.Domain, (∀ j, M.mem (v j) X) ∧ Rth_head_d r u v ∧
    ((Rth_rel_d l v ∧ Rd_entry_d (v 7) (v 8) R) ∨ Rth_rest_d l u v)

end YesMetaZFC.SetTheory.InnerModel
