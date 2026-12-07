import YesMetaZFC.Model.Forcing.Boolean.QuotientComparison
import YesMetaZFC.Model.Forcing.TwoStep.Order
import YesMetaZFC.Model.Forcing.Check.Order
import YesMetaZFC.Model.Forcing.Boolean.DenseGround
import YesMetaZFC.Model.Forcing.Boolean.QuotientGeneric
import YesMetaZFC.Model.Forcing.TwoStep.Generic.Composition

section _merged_0_QuotientStepMap
/-! # 共同条件序到实际二步迭代的稠密映射

(q,x) 映为 (q,check(x))。任意二步名称条件经一次成员匹配，可加强到这样的旧条件。
旧关系的检查名字反映真实顺序，因而此映射保持并反映序。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))
variable {Q T w u A S e L V d J P N c C R F b τ ν W D E : M.Domain}

theorem Qcp_d.step_map_l (k : Qcp_d hZF Q T w c L V d J P N C R F)
    (h : Qc_d hZF Q T w u A S e L V d J P N) (hb : M.mem b Q) (cb : Entry_d M c b T)
    (name : Qname_d Q b L d P τ) (relation : Check_d M b V ν)
    (step : Two_step_d M Q T w c τ ν W D E) (OD : Cond_order_d M D E D) :
    ∃ K, M.IsSetFunctionFromTo I K C D ∧
      (∀ v t, Entry_d M v t K ↔ M.mem v C ∧ ∃ q x s,
        KPair_d M v q x ∧ Check_d M b x s ∧ KPair_d M t q s) ∧ Dmap_d C R C D E D K := by
  have regular a (ha : M.mem a A) := ((h.family a).mp ha).1
  have below {q} (hq : Below_d M Q T w q c) : Below_d M Q T w q b :=
    ⟨hq.1,hq.2.1,h.small.trans q c b hq.1 step.base hb hq.2.2 cb⟩
  have mapped {v q x s t} (hv : M.mem v C) (pair : KPair_d M v q x)
      (check : Check_d M b x s) (out : KPair_d M t q s) : M.mem t D := by
    obtain_dep ⟨hq,nz,a,xa,qa⟩ := (k.mem_l hZF pair).mp hv
    have xs := (name.2 s q).mpr ⟨hq.1,x,a,h.projection.input_mem_of_pairMember xa,nz,check,xa,qa⟩
    exact (two_step_mem_l step out).mpr ⟨(supp_entry_l M step.closed step.root xs).1,hq,
      (name.force_l hZF h.small hb h.projection regular xa check (below hq)).mpr ⟨nz,qa⟩⟩
  let ρ : Env M 1 := ⟨fun _ => b,fun _ => b⟩
  let φ : BinarySchema 1 := { code := closedₛ set[3] ⟪ ∃ q, ∃ x, ∃ s,
    ⌜kpair_m⌝ₚ(⌜(.bound 1 : Term 3)⌝ₛ,q,x) ∧ ⌜check_m⌝ₚ(⌜(.bound 2 : Term 3)⌝ₛ,x,s) ∧
    ⌜kpair_m⌝ₚ(⌜(.newest : Term 3)⌝ₛ,q,s)⟫ }
  have sat v t : φ.denote ρ v t ↔ ∃ q x s, KPair_d M v q x ∧ Check_d M b x s ∧ KPair_d M t q s := by
    simp only [schema_eval,φ,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair_sat_l M hZF.1,check_sat_l M hZF.1,Definitional.Term.eval_weaken]
    rfl
  obtain_dep ⟨K,fn,values⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := C) (target := D) (fun v hv => by
    obtain_dep ⟨q,x,pair⟩ := k.graph v hv
    obtain_dep ⟨s,check,_,_⟩ := zf_check_l M hZF hb x
    obtain_dep ⟨t,out⟩ := (I).total q s
    exact ⟨t,(sat v t).mpr ⟨q,x,s,pair,check,out⟩⟩) (by
      intro v _ t t' ht ht'
      obtain_dep ⟨q,x,s,pair,check,out⟩ := (sat v t).mp ht
      obtain_dep ⟨q',x',s',pair',check',out'⟩ := (sat v t').mp ht'
      obtain ⟨eq₁,eq₂⟩ := kpair_injective_l M pair pair'
      subst q' x'
      have eq := check_unique_l M hZF.1 (check_ind_l M hZF) b x s s' check check'
      subst s'
      exact kpair_unique_l M hZF.1 out out') (by
      intro v t hv ht
      obtain_dep ⟨q,x,s,pair,check,out⟩ := (sat v t).mp ht
      exact mapped hv pair check out)
  have graph v t := (values v t).trans (and_congr_right fun _ => sat v t)
  have domain v t (vt : Entry_d M v t K) : (M.mem v C ∧ v ≠ C) ∧ M.mem t D ∧ t ≠ D :=
    ⟨⟨fn.input_mem_of_pairMember vt,fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) C (eq ▸ fn.input_mem_of_pairMember vt)⟩,
      fn.output_mem_of_pairMember vt,fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) D (eq ▸ fn.output_mem_of_pairMember vt)⟩
  refine ⟨K,fn,graph,dmap_of_order_l OD (fun v hv _ => (fn.2.2 v hv).imp fun t ht => ht.2) domain fn.1.2 ?_ ?_⟩
  · intro v v' t t' vt vt'
    obtain_dep ⟨hv,q,x,s,pair,check,out⟩ := (graph v t).mp vt
    obtain_dep ⟨hv',q',x',s',pair',check',out'⟩ := (graph v' t').mp vt'
    have hq := ((k.mem_l hZF pair).mp hv).1
    apply (two_step_le_l step (fn.output_mem_of_pairMember vt) (fn.output_mem_of_pairMember vt') out out').trans
    apply Iff.trans ?_ (k.le_l hZF hv hv' pair pair').symm
    exact ⟨fun ⟨qq,force⟩ => ⟨qq.2.2,check_rel_reflect_l h.small hZF hb relation check check' (below hq) force⟩,
      fun ⟨qq,xx⟩ => ⟨⟨hq.1,hq.2.1,qq⟩,check_rel_force_l h.small hZF hb relation check check' (below hq) xx⟩⟩
  · intro t ht _
    obtain_dep ⟨q,s,pair,sW,hq,member⟩ := (step.conditions t).mp ht
    have ns : Name_d M Q s := ⟨W,sW,step.closed⟩
    obtain_dep ⟨r,a,p,rq,ap,rp,eq⟩ := member.2 q (below_refl_l h.small hq.1 hq.2.1)
    obtain_dep ⟨hp,x,b',hx,nz,check,xb,pb⟩ := (name.2 a p).mp ap
    have na := check_name_l M (check_range_l M hZF) hb check
    have rc := below_trans_l h.small step.base rq hq
    have rb' := (regular b' (h.projection.output_mem_of_pairMember xb)).2.1 p r hp ⟨rq.1,rq.2.1,rp⟩ pb
    obtain_dep ⟨v,out⟩ := (I).total r x
    have hv := (k.mem_l hZF out).mpr ⟨rc,nz,b',xb,rb'⟩
    obtain_dep ⟨t',ht',vt⟩ := fn.2.2 v hv
    obtain_dep ⟨_,r',x',a',out',check',pair'⟩ := (graph v t').mp vt
    obtain_dep ⟨rr,xx⟩ := kpair_injective_l M out out'
    subst r' x'
    have aa := check_unique_l M hZF.1 (check_ind_l M hZF) b x a a' check check'
    subst a'
    have nv := check_name_l M (check_range_l M hZF) hb relation
    have refl := check_rel_force_l h.small hZF hb relation check check (below rc) (h.target.order.refl x hx)
    have rel := (rel_force_congr_l h.small hZF nv na na na ns rq.1 rq.2.1
      (eq_force_refl_l h.small hZF rq.1 na) (eq_force_symm_l hZF ns na eq)).mp refl
    exact ⟨v,t',vt,(two_step_le_l step ht' ht pair' pair).mpr ⟨rq,rel⟩⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_QuotientStepMap

section _merged_1_QuotientIdentification
/-! # 原布尔扩张与商二步扩张的识别

共同条件 (q,x) 被两侧泛型接受，都恰好等价于 H(q) 且 G(x)。
两张实际比较图的回拉滤子相同，局部稠密同构因此识别两侧的全部名称商。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))
variable {Q T w u A S e L V d J P N c C R F b τ ν W D E : M.Domain}

theorem Qcp_d.accept_l (k : Qcp_d hZF Q T w c L V d J P N C R F)
    (h : Qc_d hZF Q T w u A S e L V d J P N)
    {H G : M.Domain → Prop} (small : Generic_d M Q T w H) (big : Generic_d M L V d G)
    (read : ∀ a y, Entry_d M a y J → (G y ↔ ∃ q, H q ∧ M.mem q a))
    {v q x y} (pair : KPair_d M v q x) (vy : Entry_d M v y F) : G y ↔ H q ∧ G x := by
  have hv := k.function.input_mem_of_pairMember vy
  obtain_dep ⟨hq,_,b,xb,_⟩ := (k.mem_l hZF pair).mp hv
  have hx := h.projection.input_mem_of_pairMember xb
  obtain_dep ⟨a,z,qa,az,meet⟩ := k.value_l hZF pair vy
  have hz := h.hom.function.output_mem_of_pairMember az
  have pr := ((h.graph q a).mp qa).2
  have bounds := BooleanZF.meet_bounds_d I h.target.order meet
  constructor
  · intro gy
    have gz := big.upward y z gy hz bounds.2
    exact ⟨(ropen_condition_hit_l hZF h.small hq.1 hq.2.1 pr.2.1 pr.2.2 small).mp ((read a z az).mp gz),
      big.upward y x gy hx bounds.1⟩
  · rintro ⟨hq,gx⟩
    have gz := (read a z az).mpr ⟨q,hq,pr.2.1⟩
    obtain_dep ⟨r,gr,rx,rz⟩ := big.directed x z gx gz
    exact big.upward r y gr meet.1 ((meet.2 r (big.proper r gr).1).mpr ⟨rx,rz⟩)

theorem Qc_d.identification_l (h : Qc_d hZF Q T w u A S e L V d J P N)
    {H G : M.Domain → Prop} (small : Generic_d M Q T w H) (big : Generic_d M L V d G)
    (read : ∀ a y, Entry_d M a y J → (G y ↔ ∃ q, H q ∧ M.mem q a))
    (hc : H c) (cu : M.mem c u) (hb : M.mem b Q) (cb : Entry_d M c b T)
    (name : Qname_d Q b L d P τ) (relation : Check_d M b V ν)
    (j : M.Domain → (extension_l M hZF Q T w H).Domain) (inj : Function.Injective j)
    (checks : ∀ x t, Check_d M b x t → Qval_d M Q T w H t (j x))
    (step : Two_step_d M Q T w c τ ν W D E) (OD : Cond_order_d M D E D)
    (compose : Generic_d M D E D (Compose_generic_d M Q T w D H (Qgeneric_d j G))) :
    Miso_over_d (extension_l M hZF L V d G)
      (extension_l M hZF D E D (Compose_generic_d M Q T w D H (Qgeneric_d j G)))
      (Gval_d M L V d G) (Gval_d M D E D (Compose_generic_d M Q T w D H (Qgeneric_d j G))) := by
  obtain_dep ⟨C,R,F,k⟩ := h.conditions_l hZF c
  have OC := k.order_l hZF h
  have OL := cond_order_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF)) h.target
  obtain_dep ⟨a,ha,ca⟩ := h.principal.2.2 c cu
  obtain_dep ⟨y,hy,ay⟩ := h.hom.function.2.2 a ha
  have gy := (read a y ay).mpr ⟨c,hc,((h.graph c a).mp ca).2.2.1⟩
  have regular := k.regular_l hZF h ca ay
  have left := regular.dense_ground_l hZF OC OL k.function.1.2 big gy
    (fun x hx => k.dense_l hZF h ca ay hx.1 hx.2.1 hx.2.2)
  obtain_dep ⟨K,fn,graph,map⟩ := k.step_map_l hZF h hb cb name relation step OD
  have same : Pull_generic_d M F G = Pull_generic_d M K (Compose_generic_d M Q T w D H (Qgeneric_d j G)) := by
    funext v
    apply propext
    constructor
    · rintro ⟨x,vx,gx⟩
      have hv := k.function.input_mem_of_pairMember vx
      obtain_dep ⟨t,ht,vt⟩ := fn.2.2 v hv
      obtain_dep ⟨_,q,y,s,pair,check,out⟩ := (graph v t).mp vt
      have accepted := (k.accept_l hZF h small big read pair vx).mp gx
      exact_pack ⟨t,vt,ht,q,s,j y,out,accepted.1,checks y s check,y,accepted.2,rfl⟩
    · rintro ⟨t,vt,_,q,s,z,pair,hq,value,x,gx,xz⟩
      obtain_dep ⟨hv,q',x',s',out,check,pair'⟩ := (graph v t).mp vt
      obtain ⟨eq₁,eq₂⟩ := kpair_injective_l M pair pair'
      subst q' s'
      have x'x : x' = x := inj ((qval_unique_l (checks x' s check) value).trans xz.symm)
      subst x'
      obtain_dep ⟨y,_,vy⟩ := k.function.2.2 v hv
      exact ⟨y,vy,(k.accept_l hZF h small big read out vy).mpr ⟨hq,gx⟩⟩
  have right : Miso_over_d (extension_l M hZF C R C (Pull_generic_d M F G))
      (extension_l M hZF D E D (Compose_generic_d M Q T w D H (Qgeneric_d j G)))
      (Gval_d M C R C (Pull_generic_d M F G))
      (Gval_d M D E D (Compose_generic_d M Q T w D H (Qgeneric_d j G))) := by
    rw [same]
    exact map.ground_l hZF OC OD compose
  exact left.symm_l.trans_l right

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_QuotientIdentification
