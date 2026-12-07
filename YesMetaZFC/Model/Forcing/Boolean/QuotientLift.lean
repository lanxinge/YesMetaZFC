import YesMetaZFC.Model.Forcing.Boolean.QuotientName
import YesMetaZFC.Model.Forcing.TwoStep.Generic.Density
import YesMetaZFC.Model.Forcing.Check.Order
import YesMetaZFC.Model.Forcing.Boolean.RegularGeneric

section _merged_0_QuotientDensity
/-! # 商内稠密性的旧条件见证

任意商内稠密集的名称，均可在加强首条件后，用真正的旧目标条件命中。
见证直接从商名字的加权条目取得；不预设中间模型稠密集属于原模型。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
include hZF

theorem Qname_d.dense_witness_l {Q T w c L d P τ V ν σ x t x₀ t₀ q : M.Domain}
    (O : Cond_order_d M Q T w) (hc : M.mem c Q) (name : Qname_d Q c L d P τ)
    (relation : Check_d M c V ν) (hσ : Name_d M Q σ) (check : Check_d M c x t)
    (check₀ : Check_d M c x₀ t₀) (bound : Entry_d M x x₀ V)
    (hq : Below_d M Q T w q c) (member : Mem_force_d M Q T w q t τ)
    (dense : Forces_d M Q T w (stage_dense_m (.bound 3) (.bound 2) (.bound 1) (.bound 0))
      (stage_env_l M τ ν σ t₀) q) :
    ∃ r y s, Below_d M Q T w r q ∧ M.mem y L ∧ y ≠ d ∧ Check_d M c y s ∧
      Mem_force_d M Q T w r s τ ∧ Entry_d M y x V ∧ Mem_force_d M Q T w r s σ := by
  have nt := check_name_l M (check_range_l M hZF) hc check
  have nt₀ := check_name_l M (check_range_l M hZF) hc check₀
  have nv := check_name_l M (check_range_l M hZF) hc relation
  let ρ := stage_env_l M τ ν σ t₀
  have names : ∀ a : Term 4, Name_d M Q (a.eval ρ) := by
    intro a
    cases a with
    | free _ => exact name.1
    | bound i => exact Fin.cases nt₀ (Fin.cases hσ (Fin.cases nv (fun _ => name.1))) i
  have pushed : ∀ a : Term 5, Name_d M Q (a.eval (ρ.push t)) := by
    intro a
    cases a with
    | free i => exact names (.free i)
    | bound i => exact Fin.cases nt (fun i => names (.bound i)) i
  have all := (forces_all_l hZF.1 _ ρ q).mp dense t nt
  have xx := check_rel_force_l O hZF hc relation check check₀ hq bound
  have ex := forces_mp_l hZF.1 (forces_regular_l O hZF _ _ pushed).1
    (forces_regular_l O hZF _ _ pushed) hq.1 hq.2.1 all (by
      rw [forces_conj_l,forces_mem_l hZF.1,force_rel_at_l M hZF.1]
      exact ⟨member,xx⟩)
  obtain_dep ⟨r,hr,s,ns,body⟩ := forces_exists_dense_l hZF.1 ex q (below_refl_l O hq.1 hq.2.1)
  have parts : Mem_force_d M Q T w r s τ ∧ Rel_force_d M Q T w ν r s t ∧ Mem_force_d M Q T w r s σ := by
    simpa only [forces_conj_l,forces_mem_l hZF.1,force_rel_at_l M hZF.1] using! body
  obtain_dep ⟨v,a,b,hv,ab,vb,eq⟩ := parts.1.2 r (below_refl_l O hr.1 hr.2.1)
  obtain_dep ⟨hb,y,_,hy,yz,checkY,_,_⟩ := (name.2 a b).mp ab
  have na := check_name_l M (check_range_l M hZF) hc checkY
  let η : Env M 3 := ⟨Fin.cases ν (Fin.cases t (fun _ => σ)),fun _ => ν⟩
  let φ : UnarySchema 3 := {
    code := closedₛ .conj (rel_at_m .newest (.bound 2) (.bound 1)) (.mem .newest (.bound 3)) }
  have named : ∀ i, Name_d M Q (η.bound i) := Fin.cases nv (Fin.cases nt (fun _ => hσ))
  have body' : Forces_d M Q T w φ.code.erase (η.push s) r := by
    simp only [schema_read, φ, forces_conj_l, force_rel_at_l M hZF.1, forces_mem_l hZF.1]
    exact parts.2
  have lowered := (forces_regular_l O hZF φ.code.erase (η.push s) (by
    intro a
    cases a with
    | free _ => exact nv
    | bound i => exact Fin.cases ns named i)).1 r v hr.1 hv body'
  have transferred := (forces_name_congr_l O hZF φ η named ns na hv.1 hv.2.1 eq).mp lowered
  have final : Rel_force_d M Q T w ν v a t ∧ Mem_force_d M Q T w v a σ := by
    simpa only [schema_read, φ, forces_conj_l, force_rel_at_l M hZF.1, forces_mem_l hZF.1] using! transferred
  have vq := below_trans_l O hq.1 hv hr
  exact_pack ⟨v,y,a,vq,hy,yz,checkY,mem_force_entry_l O hZF hv.1 na hb ab vb,
    check_rel_reflect_l O hZF hc relation checkY check (below_trans_l O hc vq hq) final.1,final.2⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_QuotientDensity

section _merged_1_QuotientLift
/-! # 将中间模型的稠密名字提升到原布尔代数

在 π(Y) 内选取首阶段条件，取得旧条件见证 Z，再取 Z∧i([q])。
伴随的相容判据保证此交非零；它同时保证首阶段接受 q，因而读出稠密集中的 Z。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

noncomputable def Qhit_d (Q T w c A J L V σ b : M.Domain) : Prop := ∃ q a y x t,
  Below_d M Q T w q c ∧ M.mem a A ∧ M.mem q a ∧
  (∀ U, Ropen_d Q T w U → M.mem q U → M.MemberSubset a U) ∧
  Entry_d M a y J ∧ M.mem x L ∧ Entry_d M b y V ∧ Entry_d M b x V ∧
  Check_d M c x t ∧ Mem_force_d M Q T w q t σ

include hZF

theorem qhit_defined_l (Q T w c A J L V σ : M.Domain) : Defined_d M (Qhit_d Q T w c A J L V σ) := by
  let ρ : Env M 9 := ⟨fun i => [Q,T,w,c,A,J,L,V,σ].get i,fun _ => Q⟩
  let φ : UnarySchema 9 := { code := closedₛ set[10] ⟪ ∃ q, ∃ a, ∃ y, ∃ x, ∃ t,
    ⌜below_m⌝ₚ(⌜(.bound 1 : Term 10)⌝ₛ,⌜(.bound 2 : Term 10)⌝ₛ,⌜(.bound 3 : Term 10)⌝ₛ,q,⌜(.bound 4 : Term 10)⌝ₛ) ∧
    a ∈ ⌜(.bound 5 : Term 10)⌝ₛ ∧ q ∈ a ∧
    (∀ U, ⌜ropen_m⌝ₚ(⌜(.bound 1 : Term 10)⌝ₛ,⌜(.bound 2 : Term 10)⌝ₛ,⌜(.bound 3 : Term 10)⌝ₛ,U) → q ∈ U → a ⊆ U) ∧
    ⌜entry_m⌝ₚ(a,y,⌜(.bound 6 : Term 10)⌝ₛ) ∧ x ∈ ⌜(.bound 7 : Term 10)⌝ₛ ∧
    ⌜entry_m⌝ₚ(⌜(.newest : Term 10)⌝ₛ,y,⌜(.bound 8 : Term 10)⌝ₛ) ∧
    ⌜entry_m⌝ₚ(⌜(.newest : Term 10)⌝ₛ,x,⌜(.bound 8 : Term 10)⌝ₛ) ∧
    ⌜check_m⌝ₚ(⌜(.bound 4 : Term 10)⌝ₛ,x,t) ∧
    ⌜mem_force_m⌝ₚ(⌜(.bound 1 : Term 10)⌝ₛ,⌜(.bound 2 : Term 10)⌝ₛ,⌜(.bound 3 : Term 10)⌝ₛ,q,t,⌜(.bound 9 : Term 10)⌝ₛ)⟫ }
  refine ⟨9,φ,ρ,fun b => ?_⟩
  simp only [schema_eval,φ,Qhit_d,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_subset_iff,below_sat_l M hZF.1,ropen_sat_l hZF,entry_sat_l M hZF.1,
    check_sat_l M hZF.1,mem_force_sat_l M hZF.1,Definitional.Term.eval_weaken]
  rfl

theorem quotient_dense_l {Q T w K S e u A L V d J P c τ ν σ q a y X x t : M.Domain}
    (O : Cond_order_d M Q T w)
    (family : ∀ a, M.mem a K ↔ Ropen_d Q T w a)
    (order : ∀ a b, Entry_d M a b S ↔ M.mem a K ∧ M.mem b K ∧ M.MemberSubset a b)
    (source : BooleanZF.Boolean_d I K S e) (empty : ∀ q, ¬ M.mem q e)
    (interval : BooleanZF.Bi_d I K S u A) (target : BooleanZF.Boolean_d I L V d)
    (hom : BooleanZF.Bh_d I A S e L V d J) (fn : M.IsSetFunctionFromTo I P L A)
    (adj : ∀ b a, Entry_d M b a P → BooleanZF.Badj_d I A S L V J b a)
    (hc : M.mem c Q) (name : Qname_d Q c L d P τ) (relation : Check_d M c V ν)
    (hσ : Name_d M Q σ) (check : Check_d M c x t)
    (hq : Below_d M Q T w q c) (ay : Entry_d M a y J)
    (minimal : ∀ U, Ropen_d Q T w U → M.mem q U → M.MemberSubset a U)
    (hX : M.mem X L) (Xy : Entry_d M X y V) (Xx : Entry_d M X x V) (hx : M.mem x L)
    (dense : Forces_d M Q T w (stage_dense_m (.bound 3) (.bound 2) (.bound 1) (.bound 0))
      (stage_env_l M τ ν σ t) q) : Dense_d M L V d (Qhit_d Q T w c A J L V σ) X := by
  have small := interval.boolean_l I source
  have regular a (ha : M.mem a A) := (family a).mp ((interval.carrier a).mp ha).1
  have nonempty {a} (nz : a ≠ e) : ∃ r, M.mem r a := by
    apply Classical.byContradiction
    intro no
    exact nz (hZF.1.eq_of_same_members a e (fun r => ⟨fun hr => (no ⟨r,hr⟩).elim,fun hr => (empty r hr).elim⟩))
  intro Y hY
  obtain_dep ⟨b,hb,Yb⟩ := fn.2.2 Y hY.1
  have Yadj := adj Y b Yb
  have nz := Yadj.positive_l I small target hom.zero hY.2.1
  have by' := (Yadj.2.2 a y ay).mp (target.order.trans Y X y hY.1 hX
    (hom.function.output_mem_of_pairMember ay) hY.2.2 Xy)
  have sub := ((order b a).mp by').2.2
  obtain_dep ⟨r,rb⟩ := nonempty nz
  obtain_dep ⟨s,sq,sb⟩ := ropen_condition_refine_l hZF O hq.1 hq.2.1 minimal (regular b hb) sub rb
  obtain_dep ⟨v,checkY,_,_⟩ := zf_check_l M hZF hc Y
  have sc := below_trans_l O hc sq hq
  have member := (name.force_l hZF O hc fn regular Yb checkY sc).mpr ⟨hY.2.1,sb⟩
  have named : ∀ v : Term 4, Name_d M Q (v.eval (stage_env_l M τ ν σ t)) := by
    intro v
    cases v with
    | free _ => exact name.1
    | bound i =>
      exact Fin.cases (check_name_l M (check_range_l M hZF) hc check)
        (Fin.cases hσ (Fin.cases (check_name_l M (check_range_l M hZF) hc relation) (fun _ => name.1))) i
  have lower := (forces_regular_l O hZF _ _ named).1 q s hq.1 sq dense
  obtain_dep ⟨r,Z,tZ,rs,hZ,Zz,checkZ,memberZ,ZY,hitZ⟩ := name.dense_witness_l hZF O hc relation hσ checkY check
    (target.order.trans Y X x hY.1 hX hx hY.2.2 Xx) sc member lower
  have rc := below_trans_l O hc rs sc
  obtain_dep ⟨bZ,hbZ,Zb⟩ := fn.2.2 Z hZ
  have rbZ := ((name.force_l hZF O hc fn regular Zb checkZ rc).mp memberZ).2
  obtain_dep ⟨a',reg,ra,minimal'⟩ := ropen_condition_l hZF O rs.1 rs.2.1
  have sub' := minimal' bZ (regular bZ hbZ) rbZ
  have ha'K := (family a').mpr reg
  have ha' := (interval.carrier a').mpr ⟨ha'K,(order a' u).mpr ⟨ha'K,interval.bound,
    fun r hr => ((order bZ u).mp ((interval.carrier bZ).mp hbZ).2).2.2 r (sub' r hr)⟩⟩
  obtain_dep ⟨v',hv',av⟩ := hom.function.2.2 a' ha'
  obtain_dep ⟨m,meet⟩ := small.meet bZ a' hbZ ha'
  have global := (interval.meet_l I source hbZ ha').mp meet
  have values := ropen_meet_values_l hZF family order source ((interval.carrier bZ).mp hbZ).1 ha'K global
  have cmp := (boolean_cmp_meet_l hZF small meet).mpr (fun eq => empty r (eq ▸ (values r).mpr ⟨rbZ,ra⟩))
  obtain_dep ⟨W,wm⟩ := target.meet Z v' hZ hv'
  have positive := (boolean_cmp_meet_l hZF target wm).mp
    ((badj_cmp_l hZF small target hom (adj Z bZ Zb) av).mpr cmp)
  have bounds := BooleanZF.meet_bounds_d I target.order wm
  exact_pack ⟨W,⟨wm.1,positive,target.order.trans W Z Y wm.1 hZ hY.1 bounds.1 ZY⟩,
    r,a',v',Z,tZ,rc,ha',ra,minimal',av,hZ,bounds.2,bounds.1,checkZ,hitZ⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_QuotientLift
