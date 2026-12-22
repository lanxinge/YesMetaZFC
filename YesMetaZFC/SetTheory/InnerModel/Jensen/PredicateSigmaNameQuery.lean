import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaNames

/-! # 低名字的存在式

两个名字的见证可以同时取入存在前缀。以下模板也允许无效的程序码，
使用时只由存在性和无两个不同结果判定一个名字是否有效。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}

theoremₛ pr_s1_conj_l {d} {φ ψ : Formula 1 d}
    (hf : Pr_sigma1_d φ) (cf : φ.FreeClosed) (hg : Pr_sigma1_d ψ) (cg : ψ.FreeClosed) :
    ∃ δ : Formula 1 d, Pr_sigma1_d δ ∧ δ.FreeClosed ∧
      ∀ {N : Structure.{u}} (η : Env N d), Formula.satisfies η δ ↔ Formula.satisfies η φ ∧ Formula.satisfies η ψ := by
  induction hf with
  | bounded h => exact pr_s1_guard_l h cf hg cg
  | @existsE d φ h ih =>
    obtain ⟨a,ha,ca,read⟩ := ih (ψ := ψ.weaken) cf (hg.bind_l (fun i => .bound i.succ))
      ((Definitional.Formula.freeClosed_weaken ψ).mpr cg)
    refine ⟨.existsE a,.existsE ha,ca,fun η => ?_⟩
    simp only [Formula.satisfies_exists_iff]
    have row x : Formula.satisfies (η.push x) a ↔ Formula.satisfies (η.push x) φ ∧ Formula.satisfies η ψ := by
      rw [read,Definitional.Formula.weaken,Formula.satisfies_rename]
      rfl
    exact ⟨fun ⟨x,v⟩ => ⟨⟨x,((row x).mp v).1⟩,((row x).mp v).2⟩,
      fun ⟨⟨x,v⟩,g⟩ => ⟨x,(row x).mpr ⟨v,g⟩⟩⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hs : Spred_d I c X B R) (tr : M.TransitiveSet X)
local_alias "N₀" => smdl_structure_l I (R := R) hs.1.2.1
include hs tr

/-- 自由槽依次为名字、取值及固定参数。 -/
theoremₛ rnm_value_formula_l :
    ∃ φ : Formula 1 3, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
      ∀ η : Env N₀ 3, Formula.satisfies η φ ↔
        Rnm_value_d k X B (η.bound 2).val (η.bound 0).val (η.bound 1).val := by
  let a : Formula 1 12 := .conj (num0_m 0 (.bound 0)) (kpair0_m (.bound 9) (.bound 0) (.bound 10))
  let b : Formula 1 12 := .conj (num0_m 1 (.bound 0)) (.conj (kpair0_m (.bound 9) (.bound 0) (.bound 1))
    (rd_triple0_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)))
  let v : Formula 1 12 := pr_swc_m (.bound 10) (.bound 5) (.bound 6) (.bound 7) (.bound 8)
    (.bound 11) (.bound 2) (.bound 3) (.bound 4)
  have da : a.IsDelta0 := .conj (num0_delta_l ..) (kpair0_delta_l ..)
  have db : b.IsDelta0 := .conj (num0_delta_l ..) (.conj (kpair0_delta_l ..) (rd_triple0_delta_l ..))
  have ca : a.FreeClosed := by constructor <;> simp -implicitDefEqProofs
  have cb : b.FreeClosed := by refine ⟨?_,?_,?_⟩ <;> simp -implicitDefEqProofs
  have cv : v.FreeClosed := by balance [pr_swc_m_freeClosed, Eq.refl]
  let ψ := (pr_base_m a).disj ((pr_base_m b).conj v)
  have dψ : Pr_delta_d ψ := .disj (.pure da) (.conj (.pure db) (pr_swc_delta_l ..))
  have cψ : ψ.FreeClosed := ⟨pr_base_closed_l _ ca,pr_base_closed_l _ cb,cv⟩
  refine ⟨rt_exists_m 9 ψ,(Pr_sigma1_d.bounded dψ).rt_exists_l (n := 9),(rt_exists_closed_l _).mpr cψ,?_⟩
  intro η
  have row (u : Fin 9 → N₀.Domain) : Formula.satisfies (rt_push_d η 9 u) ψ ↔
      (Num_d 0 (u 0).val ∧ KPair_d M (η.bound 0).val (u 0).val (η.bound 1).val) ∨
      (Num_d 1 (u 0).val ∧ KPair_d M (η.bound 0).val (u 0).val (u 1).val ∧
        Rd_triple_d (u 1).val (u 2).val (u 3).val (u 4).val) ∧ Ra_cut_d B (u 5).val (u 6).val ∧
        Ra_swc_d k (η.bound 1).val (u 5).val (u 6).val (u 7).val (u 8).val
          (η.bound 2).val (u 2).val (u 3).val (u 4).val := by
    rw [Formula.satisfies_disj_iff,Formula.satisfies_conj_iff,pr_base_sat_l I k hs tr _ _ da,
      pr_base_sat_l I k hs tr _ _ db,pr_swc_sat_l k hs tr]
    simp only [a,b,Formula.satisfies_conj_iff,num0_sat_l Z.1,kpair0_sat_l Z.1,rd_triple0_sat_l Z.1]
    rfl
  rw [rt_exists_sat_l]
  constructor
  · rintro ⟨u,h⟩
    rcases (row u).mp h with zero | ⟨⟨one,tag,code⟩,cut,check⟩
    · exact .inl ⟨_,(u 0).property,zero⟩
    exact .inr ⟨_,(u 1).property,⟨_,(u 0).property,one,tag⟩,_,(u 2).property,_,(u 3).property,
      _,(u 4).property,code,_,(u 5).property,_,(u 6).property,_,(u 7).property,_,(u 8).property,cut,check⟩
  · rintro (⟨t,tx,num,tag⟩ | ⟨q,qx,⟨t,tx,num,tag⟩,a,ax,i,ix,s,sx,code,U,ux,D,dx,S,rx,W,wx,cut,check⟩)
    · exact ⟨fun _ => ⟨t,tx⟩,(row _).mpr (.inl ⟨num,tag⟩)⟩
    let u : Fin 9 → N₀.Domain := fun j =>
      [⟨t,tx⟩,⟨q,qx⟩,⟨a,ax⟩,⟨i,ix⟩,⟨s,sx⟩,⟨U,ux⟩,⟨D,dx⟩,⟨S,rx⟩,⟨W,wx⟩].get j
    exact ⟨u,(row u).mpr (.inr ⟨⟨num,tag,code⟩,cut,check⟩)⟩

end YesMetaZFC.SetTheory.InnerModel
