import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstWitness
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaNameQuery
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaProjection

/-! # 从旧名字的编号生成规范选值的成功包

把输入 i 经一张给定的旧图译为名字 w，再问名字是否有值 y。
用同一个存在式对 ⟨i,y⟩ 求解，故见证中同时保留输出和完整的局部真值记录。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hs : Spred_d I c X B R)
local_alias "N₀" => smdl_structure_l I (R := R) hs.1.2.1
include hs

private theoremₛ rnm_index_l (tr : M.TransitiveSet X) :
    ∃ ψ : Formula 1 3, Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ η : Env N₀ 3, Formula.satisfies η ψ ↔
      ∃ i, M.mem i X ∧ ∃ y, M.mem y X ∧ ∃ w, M.mem w X ∧
        KPair_d M (η.bound 0).val i y ∧ Rd_entry_d w i (η.bound 2).val ∧
          Rnm_value_d k X B (η.bound 1).val w y := by
  obtain ⟨φ,pr,hc,read⟩ := rnm_value_formula_l Z hs tr
  let g : Formula 1 6 := .conj (kpair0_m (.bound 3) (.bound 2) (.bound 1))
    (rd_entry0_m .newest (.bound 2) (.bound 5))
  have dg : g.IsDelta0 := .conj (kpair0_delta_l ..) (rd_entry0_delta_l ..)
  have cg : g.FreeClosed := by constructor <;> simp -implicitDefEqProofs
  let arg : Fin 3 → Term 6 := fun j => .bound (([0,1,4] : List (Fin 6)).get j)
  obtain ⟨ψ,hψ,cψ,test⟩ := pr_s1_guard_l (.pure dg) (pr_base_closed_l g cg) (pr.bind_l arg)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed arg (fun _ => rfl) φ).mpr hc)
  refine ⟨.existsE (.existsE (.existsE ψ)),.existsE (.existsE (.existsE hψ)),cψ,?_⟩
  intro η
  have row (i y w : N₀.Domain) :
      Formula.satisfies (((η.push i).push y).push w) ψ ↔
        (KPair_d M (η.bound 0).val i.val y.val ∧ Rd_entry_d w.val i.val (η.bound 2).val) ∧
        Rnm_value_d k X B (η.bound 1).val w.val y.val := by
    let σ := ((η.push i).push y).push w
    refine (test σ).trans (and_congr ?_ ?_)
    · rw [pr_base_sat_l I k hs tr _ _ dg]
      simp only [g,Formula.satisfies_conj_iff,kpair0_sat_l Z.1,rd_entry0_sat_l Z.1]
      rfl
    · exact (Formula.satisfies_bind_closed_l ⟨φ,hc⟩ σ .newest arg).trans (read _)
  simp only [Formula.satisfies_exists_iff]
  constructor
  · rintro ⟨i,y,w,h⟩
    have ⟨⟨tag,wi⟩,val⟩ := (row i y w).mp h
    exact ⟨_,i.property,_,y.property,_,w.property,tag,wi,val⟩
  · rintro ⟨i,ix,y,yx,w,wx,tag,wi,val⟩
    exact ⟨⟨i,ix⟩,⟨y,yx⟩,⟨w,wx⟩,(row ..).mpr ⟨⟨tag,wi⟩,val⟩⟩

theoremₛ rnm_packets_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (cl : Ra_closed_d B X) (px : M.mem p X) (fx : M.mem f X) :
    ∃ H, Ra_closed_d H X ∧ ∀ i y, M.mem i X → M.mem y X →
      ((∃ v, M.mem v X ∧ M.mem v H ∧ Ra_packet_d X v i y) ↔
        ∃ w, M.mem w X ∧ Rd_entry_d w i f ∧ Rnm_value_d k X B p w y) := by
  have tr := ja_value_trans_l K lx
  obtain ⟨ψ,hψ,cψ,read⟩ := rnm_index_l Z hs tr
  let η : Env N₀ 2 := ⟨Fin.cases ⟨p,px⟩ (fun _ => ⟨f,fx⟩),fun _ => ⟨p,px⟩⟩
  obtain_dep ⟨a,n,F,r,j,b,s,ha,jw,bw,fn,test⟩ :=
    pr_s1_query_l Z hw hs tr (fun _ h => h) px hψ cψ η (fun j => (η.bound j).property)
  have sx := rd_finite_seq_mem_l Z hw cl.1 px bw fn
  obtain_dep ⟨H,amen,law⟩ := ja_s1_projection_l Z hw oa lx hs cl ha px jw sx
  refine ⟨H,amen,?_⟩
  intro i y ix yx
  obtain_dep ⟨q,qx,tag⟩ := cl.1.pair_l k ix yx
  let z : N₀.Domain := ⟨q,qx⟩
  have sat := (law q qx).symm.trans ((test z).trans (read (η.push z)))
  constructor
  · rintro ⟨v,_,vh,u,_,t,tx,code,pair⟩
    obtain rfl := I.unique pair tag
    obtain_dep ⟨_,_,_,_,w,wx,other,wi,val⟩ := sat.mp ⟨t,tx,v,code,vh⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag other
    exact ⟨w,wx,wi,val⟩
  · rintro ⟨w,wx,wi,val⟩
    obtain_dep ⟨t,tx,v,code,vh⟩ := sat.mpr ⟨i,ix,y,yx,w,wx,tag,wi,val⟩
    exact ⟨v,cl.1 .opair q t q qx tx qx v (rd_opair_value_l Z.1 code),vh,q,qx,t,tx,code,tag⟩

end YesMetaZFC.SetTheory.InnerModel
