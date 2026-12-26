import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureMissing
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterTruth

/-! # 允许序数界和理论参数同时变化的查询

给三元组 w=⟨a,p,z⟩ 以 f(w) 编号。原始参数只放 f，由编号取回
待查条目 z 及其参数 p 和界 a。正次数继续保留同一个低阶见证 b,q,T。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}

variable {f : M.Domain}

variable (e : Extensional M) (o : Bool) in
private set_predicate Rth_cell_d / rth_cell_m (x u v:9) in M using e,o :=
  ⟪rd_triple0_sat_l(v[0],v[1],v[2],v[3]) ∧ rd_entry0_sat_l(v[0],x,v[4]) ∧
    (if o then Se_quad_d(u,v[4],v[6],v[7],v[8]) ∧ Se_quad_d(v[5],v[2],v[6],v[7],v[8])
     else Formula.satisfies_extensionalEq_iff_eq(u,v[4]) ∧ Formula.satisfies_extensionalEq_iff_eq(v[5],v[2]))⟫

private theoremₛ rth_cell_delta_l {d} (o : Bool) (x u : Term d) (v : Fin 9 → Term d) :
    (rth_cell_m o x u v).IsDelta0 := by
  refine .conj (rd_triple0_delta_l ..) (.conj (rd_entry0_delta_l ..) ?_)
  cases o
  · exact .conj (.atom ..) (.atom ..)
  · exact .conj (se_quad_delta_l ..) (se_quad_delta_l ..)

defₛ Rth_lookup_d (l : M.Models KP) (ω c X : M.Domain) (o) (x u : M.Domain) : Prop :=
  ∃ v : Fin 9 → M.Domain, (∀ j, M.mem (v j) X) ∧ Rth_cell_d o x u v ∧
    Ra_mc_row_d l ω c X (v 1) (v 5) (v 3)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 先固定读取真值关系的程序，再指定解释它的载体。
同一个自然数可在任意带谓词的层上读取对应的列。 -/
theoremₛ rth_lookup_l (hw : M.IsOmega ω) (o : Bool) :
    ∃ j, M.mem j ω ∧ ∀ {α A X c B R}, M.IsOrdinal α → Ja_value_d A α X →
      Spred_d I c X B R → Ra_closed_d B X →
        ∃ t, M.mem t X ∧ Rth_label_d X j t ∧ Rth_query_d k ω c X t (Rth_lookup_d k ω c X o) := by
  haveₛ⟨φ,pr,hc,uniform⟩ := ra_mc_formula_l Z hw
  let slot (i : Fin 9) : Term 11 := .bound ⟨i.val,by omega⟩
  let a := rth_cell_m o (.bound 9) (.bound 10) slot
  let arg : Fin 3 → Term 11 := fun j => .bound (([3,1,5] : List (Fin 11)).get j)
  have d : a.IsDelta0 := rth_cell_delta_l ..
  have b : a.FreeClosed := by balance [rth_cell_m_freeClosed, Eq.refl]
  haveₛ⟨ψ,hψ,cψ,read⟩ := pr_s1_guard_l (.pure d) (pr_base_closed_l a b) (pr.bind_l arg)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed arg (fun _ => rfl) φ).mpr hc)
  haveₛ⟨t,j,jw,_,interpret⟩ := rth_uniform_l Z hw (φ := rt_exists_m 9 ψ)
    (hψ.rt_exists_l (n := 9)) ((rt_exists_closed_l _).mpr cψ)
  refine ⟨j,jw,?_⟩
  intro α A X c B R oa lx hs amen
  have tr := ja_value_trans_l K lx
  haveₛ⟨_,px⟩ := hs.1.2.1
  let N := smdl_structure_l I (R := R) hs.1.2.1
  have test := uniform oa lx hs amen
  haveₛ⟨tx,label,run⟩ := interpret tr amen.1 (ja_nat_subset_l Z hw lx px) hs
  refine ⟨t,tx,label,run ?_⟩
  intro ρ
  have row (v : Fin 9 → N.Domain) :
      Formula.satisfies (rt_push_d ρ 9 v) ψ ↔
      Rth_cell_d o (ρ.bound 0).val (ρ.bound 1).val (fun j => (v j).val) ∧
        Ra_mc_row_d k ω c X (v 1).val (v 5).val (v 3).val := by
    let σ := rt_push_d ρ 9 v
    refine (read σ).trans (and_congr ?_ ?_)
    · have eq j : (slot j).eval σ = v j := rt_push_new_l ρ v j
      rw [pr_base_sat_l I k hs tr _ _ d]
      exact readₛ rth_cell_sat_l Z.1 ..
    · refine (Formula.satisfies_bind_closed_l ⟨φ,hc⟩ σ (.bound 10) arg).trans ?_
      let η : Env N 3 := ⟨fun j => [v 3,v 1,v 5].get j,fun _ => v 3⟩
      exact (Formula.closed_env_l _ hc (by rowₛ)).trans (test η)
  rw [rt_exists_sat_l]
  exact ⟨fun ⟨v,h⟩ => ⟨_,fun j => (v j).property,(row v).mp h⟩,
    fun ⟨v,h,p⟩ => ⟨fun j => ⟨v j,h j⟩,(row _).mpr p⟩⟩

variable {l : M.Models KP} (tr : M.TransitiveSet X) (fx : M.mem f X)
include tr fx

theoremₛ rth_lookup_zero_l :
    Rth_lookup_d l ω c X false x f ↔
      ∃ w, Rd_entry_d w x f ∧ ∃ a p z, Rd_triple_d w a p z ∧ Ra_mc_row_d l ω c X a p z := by
  constructor
  · rintro ⟨v,_,⟨tag,edge,eq,same⟩,row⟩
    have eq : f = v 4 := eq
    have same : v 5 = v 2 := same
    exact ⟨_,eq.symm ▸ edge,_,_,_,tag,same ▸ row⟩
  · rintro ⟨w,edge,a,p,z,tag,row⟩
    have wx := (rd_entry_transitive_l tr fx edge).1
    have ⟨r,pz,ar⟩ := tag
    obtain ⟨ax,rx⟩ := ar.mem_l M tr wx
    obtain ⟨px,zx⟩ := pz.mem_l M tr rx
    let v : Fin 9 → {i // M.mem i X} := fun j =>
      [⟨w,wx⟩,⟨a,ax⟩,⟨p,px⟩,⟨z,zx⟩,⟨f,fx⟩,⟨p,px⟩,⟨w,wx⟩,⟨w,wx⟩,⟨w,wx⟩].get j
    exact ⟨_,fun j => (v j).property,⟨tag,edge,rfl,rfl⟩,row⟩

theoremₛ rth_lookup_next_l (cl : Rd_closed_d X) (bx : M.mem b X) (qx : M.mem q X) (tx : M.mem T X)
    (code : Rd_quad_d u f b q T) :
    Rth_lookup_d l ω c X true x u ↔ ∃ w, Rd_entry_d w x f ∧
      ∃ a p z, Rd_triple_d w a p z ∧ ∃ y, Rd_quad_d y p b q T ∧ Ra_mc_row_d l ω c X a y z := by
  constructor
  · rintro ⟨v,_,⟨tag,edge,src,dst⟩,row⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (se_quad_l.mp src).unique_l code
    exact ⟨_,edge,_,_,_,tag,_,se_quad_l.mp dst,row⟩
  · rintro ⟨w,edge,a,p,z,tag,y,h,row⟩
    have wx := (rd_entry_transitive_l tr fx edge).1
    have ⟨r,pz,ar⟩ := tag
    obtain ⟨ax,rx⟩ := ar.mem_l M tr wx
    obtain ⟨px,zx⟩ := pz.mem_l M tr rx
    haveₛ yx := h.closed_l via []
    let v : Fin 9 → {i // M.mem i X} := fun j =>
      [⟨w,wx⟩,⟨a,ax⟩,⟨p,px⟩,⟨z,zx⟩,⟨f,fx⟩,⟨y,yx⟩,⟨b,bx⟩,⟨q,qx⟩,⟨T,tx⟩].get j
    exact ⟨_,fun j => (v j).property,⟨tag,edge,se_quad_l.mpr code,se_quad_l.mpr h⟩,row⟩

end YesMetaZFC.SetTheory.InnerModel
