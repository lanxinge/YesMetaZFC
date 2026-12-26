import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeQuery
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTheoryImage

/-! # 把任意实参的问题压到固定序数槽
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j i x y a b r A n z t D F q p u v w α : M.Domain}
variable {B Q s T G a' x' y' i' ρ σ θ p' K : M.Domain}

/-- 查询码把待验证的对象、程序、槽号和赋值都放在同一参数中。 -/
abbrev Rg_sentence_d {I : kpair_convention_l.Interpretation M} (hs : Spred_d I c X B R)
    (_ u : M.Domain) : Prop :=
  ∃ p v x a i s, KPair_d M u p v ∧ Se_quad_d p x a i s ∧ Rs_run_d hs x v a i s

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 在读取源和目标之前就固定解释式。 -/
theoremₛ rg_sentence_formula_l :
    ∃ φ : Formula 1 2, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
      ∀ {c X B R} (hs : Spred_d I c X B R), M.TransitiveSet X →
      ∀ ρ : Env (smdl_structure_l I (R := R) hs.1.2.1) 2,
        Formula.satisfies ρ φ ↔ Rg_sentence_d hs (ρ.bound 0).val (ρ.bound 1).val := by
  let tag : Formula 1 8 := set! (p v x a i s _ u)
    ⟪⌜kpair0_m⌝ₚ(u,p,v) ∧ ⌜se_quad_m⌝ₚ(p,x,a,i,s)⟫
  have dt : tag.IsDelta0 := .conj (kpair0_delta_l ..) (se_quad_delta_l ..)
  have ct : tag.FreeClosed := by closedₛ
  let arg : Fin 5 → Fin 8 := fun j => [2,1,3,4,5].get j
  haveₛ⟨ψ,pr,hc,read⟩ := pr_s1_guard_l (.pure dt) (pr_base_closed_l _ ct)
    (pr_swt_sigma1_l.bind_l fun j => .bound (arg j))
    ((Definitional.Formula.freeClosed_rename arg pr_swt_m).mpr pr_swt_closed_l)
  refine ⟨rt_exists_m 6 ψ,pr.rt_exists_l (n := 6),(rt_exists_closed_l _).mpr hc,?_⟩
  intro c X B R hs tr ρ
  let M₁ := smdl_structure_l I (R := R) hs.1.2.1
  have eval (w : Fin 6 → M₁.Domain) :
      Formula.satisfies (rt_push_d ρ 6 w) ψ ↔
        (KPair_d M (ρ.bound 1).val (w 0).val (w 1).val ∧
         Se_quad_d (w 0).val (w 2).val (w 3).val (w 4).val (w 5).val) ∧
        Rs_run_d hs (w 2).val (w 1).val (w 3).val (w 4).val (w 5).val := by
    refine (read _).trans (and_congr ((pr_base_sat_l I k hs tr _ _ dt).trans ?_) ?_)
    · exact (Formula.satisfies_conj_iff ..).trans (and_congr (kpair0_sat_l Z.1 ..) (se_quad_sat_l Z.1 ..))
    change Formula.satisfies (rt_push_d ρ 6 w) (pr_swt_m.rename arg) ↔ _
    rw [Formula.satisfies_rename]
    refine (rs_sat_iff_l hs pr_swt_closed_l _).symm.trans (iff_of_eq ?_)
    unfold Rs_run_d
    apply congrArg (Rs_sat_d hs pr_swt_m)
    rowₛ
  rw [rt_exists_sat_l]
  constructor
  · rintro ⟨w,ok⟩
    haveₛ⟨⟨uv,key⟩,run⟩ := (eval w).mp ok
    exact ⟨_,_,_,_,_,_,uv,key,run⟩
  rintro ⟨p,v,x,a,i,s,uv,key,run⟩
  obtain ⟨px,vx⟩ := uv.mem_l M tr (ρ.bound 1).property
  obtain ⟨xx,ax,ix,sx⟩ := (se_quad_l.mp key).mem_l tr px
  let w : Fin 6 → M₁.Domain := fun j => [⟨p,px⟩,⟨v,vx⟩,⟨x,xx⟩,⟨a,ax⟩,⟨i,ix⟩,⟨s,sx⟩].get j
  exact ⟨w,(eval w).mpr ⟨⟨uv,key⟩,run⟩⟩

variable (hs : Spred_d I c X B R)
include hs

/-- 将查询对象也编入参数。这样即使 x 不在低序数域，
仍能用 ω 上的一条固定记录判定这个问题。 -/
theoremₛ rg_sentence_l (hw : M.IsOmega ω) (tr : M.TransitiveSet X) (cl : Rd_closed_d X) :
    ∃ t, M.mem t X ∧ Rth_query_d k ω c X t (Rg_sentence_d hs) := by
  haveₛ⟨_,dx⟩ := hs.1.2.1
  haveₛ⟨_,pr,hc,read⟩ := rg_sentence_formula_l Z (M := M)
  exact rth_query_l Z hw tr cl (cl.naturals_l Z hw dx) hs pr hc (read hs tr)

/-- 在一个非空界上读程序执行的真值，允许赋值取遍整个载体。 -/
theoremₛ Rth_query_d.program_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lx : Ja_value_d A α X) (cl : Ra_closed_d B X)
    (sx : M.MemberSubset σ X) (next : Rth_next_d k ω c X θ D σ G)
    (query : Rth_query_d k ω c X t (Rg_sentence_d hs))
    (code : Ss1_formula_d I ω a n F r) (iw : M.mem i ω) (sX : M.mem s X)
    (xx : M.mem x X) (pack : Se_quad_d p x a i s) (hit : Rth_at_d G b p Q)
    (ob : M.IsOrdinal b) (sub : M.MemberSubset b X) (zb : M.mem z b) :
    Rd_entry_d z t Q ↔ ∃ w, Rg_input_d X D σ w ∧ Ssk_wit_d I ω c X w a i s x := by
  refine (query.next_l cl.1 sx next hit ob sub).trans ((and_iff_right zb).trans ?_)
  constructor
  · rintro ⟨b,bs,q,qx,T,tx,line,u,⟨w,qt,y,bw,py⟩,p',y',x',a',i',s',key,tag,run⟩
    obtain ⟨rfl,rfl⟩ := I.injective py key
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (se_quad_l.mp pack).unique_l (se_quad_l.mp tag)
    have input : Rg_input_d X D σ y := ⟨b,bs,q,qx,T,tx,line,w,qt,bw⟩
    exact ⟨y,input,(rs_run_iff_l Z hs hw oa lx cl xx (input.mem_l Z cl.1 sx) code iw sX).mp run⟩
  rintro ⟨y,input,yes⟩
  have run := (rs_run_iff_l Z hs hw oa lx cl xx (input.mem_l Z cl.1 sx) code iw sX).mpr yes
  obtain ⟨b,bs,q,qx,T,tx,line,w,qt,bw⟩ := input
  haveₛ⟨u,py⟩ := I.total p y
  exact ⟨b,bs,q,qx,T,tx,line,u,⟨w,qt,y,bw,py⟩,p,y,x,a,i,s,py,pack,run⟩

end YesMetaZFC.SetTheory.InnerModel
