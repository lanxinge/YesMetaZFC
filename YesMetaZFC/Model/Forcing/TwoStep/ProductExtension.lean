import YesMetaZFC.Model.Forcing.Order.ProductRight
import YesMetaZFC.Model.Forcing.Boolean.DenseGround
import YesMetaZFC.Model.Forcing.TwoStep.Order
import YesMetaZFC.Model.Forcing.Check.Order
import YesMetaZFC.Model.Forcing.TwoStep.Names.Isomorphism
import YesMetaZFC.Model.Forcing.TwoStep.Names.Check

section _merged_0_Product
/-! # 地模型积与常值二步迭代

(q,p) 映为 (q,check(p))。名字成员匹配给出每个二步条件以下的旧条件，
旧关系的规范名字反映顺序，因此这张实际图稠密且保持、反映序。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

theorem Prod_d.step_map_l {Q T P U C R b A ν W D E : M.Domain}
    (product : Prod_d hZF Q T P U C R)
    (O : Cond_order_d M Q T Q) (L : Cond_order_d M P U P)
    (hb : M.mem b Q) (top : ∀ q, M.mem q Q → Entry_d M q b T)
    (name : Check_d M b P A) (relation : Check_d M b U ν)
    (step : Two_step_d M Q T Q b A ν W D E) (OD : Cond_order_d M D E D) :
    ∃ F, M.IsSetFunctionFromTo I F C D ∧
      (∀ v t, Entry_d M v t F ↔ M.mem v C ∧ ∃ q p s,
        KPair_d M v q p ∧ Check_d M b p s ∧ KPair_d M t q s) ∧ Dmap_d C R C D E D F := by
  have below {q} (hq : M.mem q Q) : Below_d M Q T Q q b :=
    ⟨hq,fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) Q (eq ▸ hq),top q hq⟩
  have coeff {v q p} (hv : M.mem v C) (pair : KPair_d M v q p) : M.mem q Q ∧ M.mem p P := by
    obtain_dep ⟨q',hq,p',hp,pair'⟩ := (product.pair v).mp hv
    obtain ⟨eq₁,eq₂⟩ := kpair_injective_l M pair' pair
    exact ⟨eq₁ ▸ hq,eq₂ ▸ hp⟩
  have mapped {v q p s t} (hv : M.mem v C) (pair : KPair_d M v q p)
      (check : Check_d M b p s) (out : KPair_d M t q s) : M.mem t D := by
    have hp := coeff hv pair
    have entry := (check_entry_l M hZF.1 (check_ind_l M hZF) (KP.exists_pair (ZF.modelsKP hZF)) name s b).mpr
      ⟨rfl,p,hp.2,check⟩
    exact (two_step_mem_l step out).mpr ⟨(supp_entry_l M step.closed step.root entry).1,
      below hp.1,check_mem_force_l O hZF hb check name hp.1 (top q hp.1) hp.2⟩
  let ρ : Env M 1 := ⟨fun _ => b,fun _ => b⟩
  let φ : BinarySchema 1 := { code := closedₛ set[3] ⟪∃ q p s,
    ⌜kpair_m⌝ₚ(⌜(.bound 1 : Term 3)⌝ₛ,q,p) ∧ ⌜check_m⌝ₚ(⌜(.bound 2 : Term 3)⌝ₛ,p,s) ∧
      ⌜kpair_m⌝ₚ(⌜(.newest : Term 3)⌝ₛ,q,s)⟫ }
  have sat v t : φ.denote ρ v t ↔ ∃ q p s, KPair_d M v q p ∧ Check_d M b p s ∧ KPair_d M t q s := by
    simp only [schema_eval,φ,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair_sat_l M hZF.1,check_sat_l M hZF.1,Definitional.Term.eval_weaken]
    rfl
  obtain_dep ⟨F,fn,values⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := C) (target := D)
    (fun v hv => by
      obtain_dep ⟨q,_,p,_,pair⟩ := (product.pair v).mp hv
      obtain_dep ⟨s,check,_,_⟩ := zf_check_l M hZF hb p
      obtain_dep ⟨t,out⟩ := (I).total q s
      exact ⟨t,(sat v t).mpr ⟨q,p,s,pair,check,out⟩⟩)
    (by
      intro v _ t t' ht ht'
      obtain_dep ⟨q,p,s,pair,check,out⟩ := (sat v t).mp ht
      obtain_dep ⟨q',p',s',pair',check',out'⟩ := (sat v t').mp ht'
      obtain ⟨eq₁,eq₂⟩ := kpair_injective_l M pair pair'
      subst q' p'
      have eq := check_unique_l M hZF.1 (check_ind_l M hZF) b p s s' check check'
      subst s'
      exact kpair_unique_l M hZF.1 out out')
    (by
      intro v t hv ht
      obtain_dep ⟨q,p,s,pair,check,out⟩ := (sat v t).mp ht
      exact mapped hv pair check out)
  have graph v t := (values v t).trans (and_congr_right fun _ => sat v t)
  have domain v t (vt : Entry_d M v t F) : (M.mem v C ∧ v ≠ C) ∧ M.mem t D ∧ t ≠ D :=
    ⟨⟨fn.input_mem_of_pairMember vt,fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) C (eq ▸ fn.input_mem_of_pairMember vt)⟩,
      fn.output_mem_of_pairMember vt,fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) D (eq ▸ fn.output_mem_of_pairMember vt)⟩
  refine ⟨F,fn,graph,dmap_of_order_l OD (fun v hv _ => (fn.2.2 v hv).imp fun t ht => ht.2) domain fn.1.2 ?_ ?_⟩
  · intro v v' t t' vt vt'
    obtain_dep ⟨hv,q,p,s,pair,check,out⟩ := (graph v t).mp vt
    obtain_dep ⟨hv',q',p',s',pair',check',out'⟩ := (graph v' t').mp vt'
    have hq := (coeff hv pair).1
    apply (two_step_le_l step (fn.output_mem_of_pairMember vt) (fn.output_mem_of_pairMember vt') out out').trans
    constructor
    · rintro ⟨qq,force⟩
      exact (product.order v v').mpr ⟨hv,hv',q,p,q',p',pair,pair',qq.2.2,
        check_rel_reflect_l O hZF hb relation check check' (below hq) force⟩
    · intro vv
      obtain_dep ⟨_,_,r,x,r',x',px,px',rr,xx⟩ := (product.order v v').mp vv
      obtain ⟨eq₁,eq₂⟩ := kpair_injective_l M px pair
      obtain ⟨eq₃,eq₄⟩ := kpair_injective_l M px' pair'
      subst r x r' x'
      exact ⟨⟨hq,(below hq).2.1,rr⟩,check_rel_force_l O hZF hb relation check check' (below hq) xx⟩
  · intro t ht _
    obtain_dep ⟨q,s,pair,sW,hq,member⟩ := (step.conditions t).mp ht
    have ns : Name_d M Q s := ⟨W,sW,step.closed⟩
    obtain_dep ⟨r,a,k,rq,ak,_,eq⟩ := member.2 q (below_refl_l O hq.1 hq.2.1)
    obtain_dep ⟨_,p,hp,check⟩ := (check_entry_l M hZF.1 (check_ind_l M hZF)
      (KP.exists_pair (ZF.modelsKP hZF)) name a k).mp ak
    have na := check_name_l M (check_range_l M hZF) hb check
    obtain_dep ⟨v,out⟩ := (I).total r p
    have hv := (product.pair v).mpr ⟨r,rq.1,p,hp,out⟩
    obtain_dep ⟨t',ht',vt⟩ := fn.2.2 v hv
    obtain_dep ⟨_,r',p',a',out',check',pair'⟩ := (graph v t').mp vt
    obtain_dep ⟨rr,pp⟩ := kpair_injective_l M out out'
    subst r' p'
    have aa := check_unique_l M hZF.1 (check_ind_l M hZF) b p a a' check check'
    subst a'
    have nv := check_name_l M (check_range_l M hZF) hb relation
    have refl := check_rel_force_l O hZF hb relation check check (below rq.1) (L.refl p hp)
    have rel := (rel_force_congr_l O hZF nv na na na ns rq.1 rq.2.1
      (eq_force_refl_l O hZF rq.1 na) (eq_force_symm_l hZF ns na eq)).mp refl
    exact ⟨v,t',vt,(two_step_le_l step ht' ht pair' pair).mpr ⟨rq,rel⟩⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_Product

section _merged_1_ProductExtension
/-! # 积泛型与二次扩张的同一地参数识别

首阶段泛型 H 和 M[H] 上的旧条件泛型 G 产生实际积泛型 H×G。
稠密 check 图与二步展开合成同构，原模型每个参数沿两条路径得到相同值。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)

noncomputable def Prod_generic_d {Q T q : M.Domain} {H : M.Domain → Prop}
    (C : M.Domain) (j : M.Domain → (extension_l M hZF Q T q H).Domain)
    (G : (extension_l M hZF Q T q H).Domain → Prop) (c : M.Domain) : Prop :=
  M.mem c C ∧ ∃ a b, KPair_d M c a b ∧ H a ∧ G (j b)

theorem Prod_d.extension_values_l {Q T P U C R b : M.Domain}
    (product : Prod_d hZF Q T P U C R)
    (O : Cond_order_d M Q T Q) (L : Cond_order_d M P U P) (OP : Cond_order_d M C R C)
    (top : ∀ q, M.mem q Q → Entry_d M q b T)
    {H : M.Domain → Prop} (small : Generic_d M Q T Q H) (hb : H b)
    (j : M.Domain → (Internal.extension_l M hZF Q T Q H).Domain)
    (checks : ∀ x t, Check_d M b x t → Qval_d M Q T Q H t (j x))
    {J : (Internal.extension_l M hZF Q T Q H).Domain}
    (order : ∀ x y, (Internal.extension_l M hZF Q T Q H).mem x (j P) →
      (Internal.extension_l M hZF Q T Q H).mem y (j P) →
      (Entry_d (Internal.extension_l M hZF Q T Q H) x y (j U) ↔
        Entry_d (Internal.extension_l M hZF Q T Q H) x y J))
    (K : Cond_order_d (Internal.extension_l M hZF Q T Q H) (j P) J (j P))
    {G : (Internal.extension_l M hZF Q T Q H).Domain → Prop}
    (generic : Generic_d (Internal.extension_l M hZF Q T Q H) (j P) J (j P) G) :
    let X := Internal.extension_l M hZF C R C (Prod_generic_d hZF C j G)
    let E := Internal.extension_l M hZF Q T Q H
    let Y := Internal.extension_l E (preserves_zf_l O hZF small) (j P) J (j P) G
    Generic_d M C R C (Prod_generic_d hZF C j G) ∧
      ∃ D F, (∀ v t, Entry_d M v t F ↔ M.mem v C ∧ ∃ q p s,
        KPair_d M v q p ∧ Check_d M b p s ∧ KPair_d M t q s) ∧
        (∀ v t, Entry_d M v t F → M.mem t D) ∧
        ∃ f : X.Domain → Y.Domain, (∀ a b, a ∈ b ↔ f a ∈ f b) ∧ Function.Injective f ∧ Function.Surjective f ∧
          (∀ x a, Gval_d M C R C (Prod_generic_d hZF C j G) x a ↔ Gval_d E (j P) J (j P) G (j x) (f a)) ∧
          ∀ a s t, Qval_d M C R C (Prod_generic_d hZF C j G) s a → Nmap_d M F s t →
            Curry_val_d M hZF Q T Q D H (j P) J G t (f a) := by
  have hbQ := (small.proper b hb).1
  obtain_dep ⟨A,name,na,_⟩ := zf_check_l M hZF hbQ P
  obtain_dep ⟨ν,relation,nν,_⟩ := zf_check_l M hZF hbQ U
  have pre := check_preord_force_l O hZF hbQ name relation ⟨L.refl,L.trans⟩
    (below_refl_l O hbQ (small.proper b hb).2)
  obtain_dep ⟨W,D,E,_,step,OD⟩ := two_step_l O hZF na nν hbQ pre
  have compose := (two_step_compose_l O hZF small step OD hb (checks P A name) (checks U ν relation) ((generic_order_l order G).mpr generic)).1
  obtain_dep ⟨F,_,graph,map⟩ := product.step_map_l hZF O L hbQ top name relation step OD
  have same : Pull_generic_d M F (Compose_generic_d M Q T Q D H G) = Prod_generic_d hZF C j G := by
    funext v
    apply propext
    constructor
    · rintro ⟨t,vt,_,q,s,x,pair,hq,sx,hx⟩
      obtain_dep ⟨hv,q',p,s',out,check,pair'⟩ := (graph v t).mp vt
      obtain ⟨eq₁,eq₂⟩ := kpair_injective_l M pair pair'
      subst q' s'
      have eq := qval_unique_l (checks p s check) sx
      exact_pack ⟨hv,q,p,out,hq,eq.symm ▸ hx⟩
    · rintro ⟨hv,q,p,pair,hq,hp⟩
      obtain_dep ⟨t,vt⟩ := map.total v hv (fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) C (eq ▸ hv))
      obtain_dep ⟨_,q',p',s,pair',check,out⟩ := (graph v t).mp vt
      obtain ⟨eq₁,eq₂⟩ := kpair_injective_l M pair pair'
      subst q' p'
      exact_pack ⟨t,vt,(map.domain v t vt).2.1,q,s,j p,out,hq,checks p s check,hp⟩
  have reg := map.regular_l OD
  obtain_dep ⟨d,hd⟩ := compose.inhabited
  have hit := reg.dense_hit_l hZF OD compose hd (fun q hq => map.dense q hq.1 hq.2.1)
  have productGeneric := reg_generic_l OP OD hZF reg compose hit
  obtain_dep ⟨e,ev,em,ei,eo,eg⟩ := reg.dense_ground_values_l hZF OP OD map.functional compose hd
    (fun q hq => map.dense q hq.1 hq.2.1)
  obtain_dep ⟨f,values,mem,inj,onto⟩ := two_step_iso_l O hZF small step OD
    (checks P A name) (checks U ν relation) order K generic hb
  have ground := curry_ground_l O hZF small step K generic compose f values inj hb j checks
  dsimp only
  rw [← same]
  exact_pack ⟨productGeneric,D,F,graph,fun v t vt => (map.domain v t vt).2.1,f ∘ e,
      fun a b => (em a b).trans (mem _ _),inj.comp ei,onto.comp eo,
      fun x a => (eg x a).trans (ground x _),fun a s t hs ht => values _ t (ev a s t hs ht)⟩

theorem Prod_d.extension_l {Q T P U C R b : M.Domain}
    (product : Prod_d hZF Q T P U C R)
    (O : Cond_order_d M Q T Q) (L : Cond_order_d M P U P) (OP : Cond_order_d M C R C)
    (top : ∀ q, M.mem q Q → Entry_d M q b T)
    {H : M.Domain → Prop} (small : Generic_d M Q T Q H) (hb : H b)
    (j : M.Domain → (Internal.extension_l M hZF Q T Q H).Domain)
    (checks : ∀ x t, Check_d M b x t → Qval_d M Q T Q H t (j x))
    {J : (Internal.extension_l M hZF Q T Q H).Domain}
    (order : ∀ x y, (Internal.extension_l M hZF Q T Q H).mem x (j P) →
      (Internal.extension_l M hZF Q T Q H).mem y (j P) →
      (Entry_d (Internal.extension_l M hZF Q T Q H) x y (j U) ↔
        Entry_d (Internal.extension_l M hZF Q T Q H) x y J))
    (K : Cond_order_d (Internal.extension_l M hZF Q T Q H) (j P) J (j P))
    {G : (Internal.extension_l M hZF Q T Q H).Domain → Prop}
    (generic : Generic_d (Internal.extension_l M hZF Q T Q H) (j P) J (j P) G) :
    Generic_d M C R C (Prod_generic_d hZF C j G) ∧
      Miso_over_d (Internal.extension_l M hZF C R C (Prod_generic_d hZF C j G))
        (Internal.extension_l (Internal.extension_l M hZF Q T Q H) (preserves_zf_l O hZF small) (j P) J (j P) G)
        (Gval_d M C R C (Prod_generic_d hZF C j G))
        (fun x => Gval_d (Internal.extension_l M hZF Q T Q H) (j P) J (j P) G (j x)) := by
  obtain_dep ⟨g,_,_,_,_,f,fm,fi,fo,fg,_⟩ := product.extension_values_l hZF O L OP top small hb j checks order K generic
  exact_pack ⟨g,f,fm,fi,fo,fg⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_ProductExtension
