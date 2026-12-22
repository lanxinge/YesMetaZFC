import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureColumn
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDefinable

/-! # 可定义而缺失的子集迫使有限级纯理论缺失

设原程序的根在第 r 行。若直至下标 r+1 的各级投射都高于 κ，
在第 r 级计算整条程序，再从下一级 κ 处的一张理论表截出原集合。
论证只用传递性、基本运算封闭性和真实的公式解释。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}

variable (l : M.Models KP) in
set_predicate Rth_drop_d / rth_drop_m (ω c X θ κ n D ρ) in M using l,l.1 :=
  ⟪Rth_level_d(ω,c,X,θ,n,D,ρ) ∧ ρ ⊆ κ ∧ Rth_above_d(ω,c,X,θ,κ,n)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (ot : M.IsOrdinal θ) (tr : M.TransitiveSet X)
  (cl : Rd_closed_d X) (tx : M.MemberSubset θ X) (hs : Spred_d I c X A R)
  (kt : M.mem κ θ)
include hw ot tr cl tx hs kt

/-- 只用根号以前的 ω 理论和最后一级 κ 处的完整表。 -/
theoremₛ rth_capture_l (ha : Sformula_d I ω a m F r) (dw : M.mem δ ω)
    (sn : M.IsSetFunctionFromTo I s δ X) (ux : M.mem u X) (iw : M.mem i ω)
    (read : ∀ x, M.mem x W ↔ M.mem x κ ∧ Ssk_wit_d I ω c X u a i s x)
    (rn : M.SuccessorOf n r) (g : Rth_level_d k ω c X θ n G σ)
    (large : Rth_above_d k ω c X θ ω n) (full : Rth_full_d X G κ) : M.mem W X := by
  have kx : M.MemberSubset κ X := fun x h => tx x (ot.transitive κ kt x h)
  obtain_dep ⟨D,ρ,h,next⟩ := g.prev_l hw rn
  have wr := large r rn.predecessor_mem _ _ h
  have wx := tr ω (tx ω (h.unfold_l.2.1.sub_l ot _ wr))
  have low : Rth_above_d k ω c X θ ω r := fun j jr => large j ((rn j).mpr (.inl jr))
  obtain_dep ⟨t,tc,query⟩ := rth_eval_query_l Z hw tr cl wx hs
  obtain_dep ⟨b,bw,bound,ib,_⟩ := sbound_above_l I Z hw ha.2.1 iw dw
  obtainₛ E,space := ⟪b ⟶ X⟫ using I
  have good := h.correct_l Z ha.2.1 bound space hw ot tx tr cl bw query low
  -- 原参数列用默认值填满，再限制到程序的全部读写槽。
  obtain_dep ⟨f,fill,fn⟩ := senv_fill_exists_l I Z sn ux (ω := ω)
  obtainₛ v,cut := ⟪f ↾ b⟫ using I
  have sub := (hw.isOrdinal k).transitive b bw
  have vf := cut.isSetFunctionFromTo fn sub
  have agree : Senv_agree_d I b f v := fun j y jb =>
    ⟨fun jy => (cut.2 j y).mpr ⟨jb,jy⟩,fun jy => ((cut.2 j y).mp jy).2⟩
  have fx := (ha.1.mem_l M tr (rd_sformula_mem_l Z hw cl wx ha)).1
  obtain_dep ⟨C,cx,column⟩ := good.column_l Z hw ot tr cl tx hs kt h.unfold_l.2.1 wr next full
    fx tc ha.2.1.1 ha.2.2 (fun _ h => h) bw space ((space v).mpr vf) ib
  obtainₛ U,all := ⟪ω ⟶ X⟫ using I
  have eq : W = C := by
    refine Z.1.eq_of_same_members W C fun x => (read x).trans (Iff.trans ?_ (column x).symm)
    refine and_congr_right fun xk => ?_
    have xx := kx x xk
    obtain_dep ⟨f',ff',fn'⟩ := senv_update_exists_l I Z fn iw xx
    rw [ssk_wit_decode_l I Z.1 dw sn fill ff',satisfies_decode_l I Z.1 hs.1 ha all]
    have val {y} (up : Senv_update_d I v i x y) :=
      ssat_spaces_l I Z (R := R) ha.2.1 bound all space sub (fun _ h => h) ha.2.2
        ((all f').mpr fn') ((space y).mpr (up.function_l I vf ib xx)) (agree.update_l I ff' up)
    constructor
    · intro yes
      obtain_dep ⟨y,up,_⟩ := senv_update_exists_l I Z vf ib xx
      exact ⟨y,up,(val up).mp yes⟩
    · exact fun ⟨_,up,yes⟩ => (val up).mpr yes
  exact eq.symm ▸ cx

/-- 原程序的根号再加一就是首次缺失下标的一个上界。 -/
theoremₛ rth_drop_bound_l (ha : Sformula_d I ω a m F r) (dw : M.mem δ ω)
    (sn : M.IsSetFunctionFromTo I s δ X) (ux : M.mem u X) (iw : M.mem i ω)
    (read : ∀ x, M.mem x W ↔ M.mem x κ ∧ Ssk_wit_d I ω c X u a i s x)
    (out : ¬ M.mem W X) (rn : M.SuccessorOf n r) :
    ∃ j D ρ, M.MemberSubset j n ∧ Rth_drop_d k ω c X θ κ j D ρ := by
  have ow := hw.isOrdinal k
  have ok := ot.mem kt
  have wk : M.MemberSubset ω κ := by
    rcases KP.ordinal_trichotomy_l k ow ok with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact ok.transitive _ lt
    · have fin : Finite_d I ω κ := ⟨κ,gt,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
      have sub : M.MemberSubset W κ := fun x h => ((read x).mp h).1
      exact (out (rd_finite_mem_l Z hw cl ux (ZF.finite_subset_l I Z fin sub)
        (fun x h => tr κ (tx κ kt) x (sub x h)))).elim
  have rw' := ow.transitive _ ha.2.1.1 r ha.2.2
  obtain_dep ⟨n',rn',nw⟩ := hw.1.2 r rw'
  have nw : M.mem n ω := rn'.eq Z.1 rn ▸ nw
  obtainₛ B,cut := ⟪j ∈ ω | j ⊆ n ∧ ∃ D s, Rth_level_d(ω,c,X,θ,j,D,s) ∧ s ⊆ κ⟫
  have high {j D ρ} (g : Rth_level_d k ω c X θ j D ρ) (jn : M.MemberSubset j n)
      (no : ¬ M.mem j B) : M.mem κ ρ := by
    have bad (sub : M.MemberSubset ρ κ) := no ((cut j).mpr ⟨g.unfold_l.1,jn,D,ρ,g,sub⟩)
    rcases KP.ordinal_trichotomy_l k (g.unfold_l.2.1.ordinal_l ot) ok with eq | lt | gt
    · exact (bad (eq ▸ fun _ h => h)).elim
    · exact (bad (ok.transitive _ lt)).elim
    · exact gt
  have hit : ∃ j, M.mem j B := by
    apply Classical.byContradiction
    intro no
    obtain_dep ⟨G,σ,g⟩ := rth_level_exists_l Z hw ot c X n nw
    have large : Rth_above_d k ω c X θ ω n := by
      intro j jn D ρ h
      have kr := high h ((ow.mem nw).transitive _ jn) (fun jb => no ⟨j,jb⟩)
      exact KP.ordinal_mem_transitive_of_subset_l k ow ok wk (h.unfold_l.2.1.ordinal_l ot).transitive kr
    have ks := high g (fun _ h => h) (fun h => no ⟨n,h⟩)
    exact out (rth_capture_l Z hw ot tr cl tx hs kt ha dw sn ux iw read rn g large (g.unfold_l.2.1.2 κ ks))
  obtain_dep ⟨j,jb,least⟩ := KP.mem_minimal_exists_d k hit
  obtain_dep ⟨jw,jn,D,ρ,g,rk⟩ := (cut j).mp jb
  refine ⟨j,D,ρ,jn,g,rk,?_⟩
  intro v vj S σ h
  exact high h (fun x xv => jn x ((ow.mem jw).transitive _ vj _ xv)) (fun vb => least v vb vj)

/-- 内部可定义的 κ 子集在载体外时，存在最小的纯理论缺失级。
    对解释谓词不要求截取封闭性。 -/
theoremₛ Ra_def_subset_d.project_l (h : Ra_def_subset_d I ω c X κ W) (out : ¬ M.mem W X) :
    ∃ n D ρ, Rth_drop_d k ω c X θ κ n D ρ := by
  obtain_dep ⟨a,m,F,r,b,s,u,i,ha,bw,sn,ux,iw,read⟩ := h
  obtain_dep ⟨n,rn,_⟩ := hw.1.2 r ((hw.isOrdinal k).transitive _ ha.2.1.1 _ ha.2.2)
  balance via [rth_drop_bound_l Z hw ot tr cl tx hs kt ha bw sn ux iw read out rn]

end YesMetaZFC.SetTheory.InnerModel
