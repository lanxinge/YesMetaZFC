import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelEvaluation

/-! # 从移位定义抽取同一份内部见证
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j f f' i x y a b r A n h H F q : M.Domain}
variable {p v w η B s W G W' K C l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

include Z in
private theoremₛ rj_answer_l {g : Ru_kind M} (args : Rj_args_d X g W)
    (mem : ∀ w, Rj_arg_d X g w → M.mem w X)
    (sx : Spred_d I c X A R) (px : M.mem p X)
    {φ : Formula 1 4} (hc : φ.FreeClosed)
    {Φ : M.Domain → M.Domain → Prop} {G : (Fin 3 → M.Domain) → Prop}
    {H : (Fin 4 → M.Domain) → Prop}
    (val : Rj_val_d X g (l := 2) (fun v => Φ (v 0) (v 1)) G)
    (read : ∀ v, (∀ i, M.mem (v i) X) → (G v ↔ H (Fin.cases p v)))
    (sat : ∀ η : Env (smdl_structure_l I (R := R) sx.1.2.1) 4,
      Formula.satisfies η φ ↔ H (fun i => (η.bound i).val))
    (run : ∀ p w x y, M.mem p X → M.mem w X → M.mem x X → M.mem y X →
      (Rj_cell_d k ω c X a i s p w x y ↔ Rs_sat_d sx φ (fun j => [p,w,x,y].get j)))
    (xx : M.mem x X) (yx : M.mem y X) :
    Φ x y ↔ Rj_answer_d k ω c X W a i s p x y := by
  let v : Fin 2 → M.Domain := fun j => [x,y].get j
  have inside : ∀ i, M.mem (v i) X := by rowₛ
  refine (val v inside).trans (exists_congr fun w =>
    (and_congr (args w).symm Iff.rfl).trans (and_congr_right fun hw => ?_))
  have wx := mem _ ((args w).mp hw)
  let η : Env (smdl_structure_l I (R := R) sx.1.2.1) 4 :=
    envₛ[⟨p,px⟩,⟨w,wx⟩,⟨x,xx⟩,⟨y,yx⟩]
  refine (read _ (Fin.cases wx inside)).trans (Iff.trans ?_ (run p w x y px wx xx yx).symm)
  have eq : (fun j : Fin 4 => [p,w,x,y].get j) = (fun i => (η.bound i).val) := by rowₛ
  rw [eq,rs_sat_iff_l sx hc,sat]
  exact iff_of_eq (congrArg H (by rowₛ))

include Z

/-- 逆向编译不选择名字的唯一语法。不同程序只要在原图上正确即可。 -/
theoremₛ Rj_graph_d.internal_l (hw : M.IsOmega ω)
    {sx : Spred_d I c X A R} {sy : Spred_d I e Y B S} {g h : Ru_kind M}
    (lang : Rj_lang_d k X Y j g h) (cy : Rd_closed_d Y)
    (left : Rj_args_d X g W) (right : Rj_args_d Y h W') (sub : M.MemberSubset C Y)
    (graph : Rj_graph_d sx sy j g h C f f') :
    Rji_graph_d k ω c X W e Y W' j C f f' := by
  haveₛ⟨Ψ,⟨G,H,⟨p,q,pq,_,_,⟨φ,pr,hc,src,dst⟩,v,w⟩,first,second⟩,ok⟩ := graph
  haveₛ⟨a,n,F,r,i,s,b,code,iw,bw,fn,run⟩ := rj_compile_l Z hw pr hc
  have px := lang.map.inject.1.input_mem_of_pairMember pq
  have qy := lang.map.inject.1.output_mem_of_pairMember pq
  have fixed i (iw : M.mem i ω) := lang.map.natural_l Z hw lang.tx iw (lang.cx.naturals_l Z hw px _ iw)
  have ss := lang.map.fixed_tuple_l Z hw lang.tx lang.cx px fixed bw (fn0_of_function_l k fn)
  refine ⟨a,n,F,r,i,iw,s,p,q,code,ss,pq,fun x xx y yx => ?_,fun x xc y yy => (ok x xc y yy).trans ?_⟩
  · exact rj_answer_l Z left lang.mx sx px hc (Φ := fun x y => Rd_entry_d x y f) first v src (run sx lang.tx lang.cx) xx yx
  exact rj_answer_l Z right lang.my sy qy hc second w dst (run sy lang.ty cy) (sub _ xc) yy

end YesMetaZFC.SetTheory.InnerModel
