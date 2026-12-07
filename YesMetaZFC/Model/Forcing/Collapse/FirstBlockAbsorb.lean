import YesMetaZFC.Model.Forcing.Collapse.ProductRankAbsorption
import YesMetaZFC.Model.Forcing.Collapse.ProductGroundComparison

/-! # 原乘积实际首块的稠密吸收 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}} (z : M.Models ZF)

/-- 像落在同一正锥且稠密时，约减由先取稠密像再用单调性给出。 -/
theorem dmap_local_l {P U Q V g d : M.Domain} (OQ : Cond_order_d M Q V Q) (dQ : M.mem d Q)
    (total : ∀ p, M.mem p P → p ≠ P → ∃ x, Entry_d M p x g)
    (domain : ∀ p q, Entry_d M p q g → M.mem p P ∧ p ≠ P ∧ M.mem q Q ∧ q ≠ Q)
    (functional : ∀ p x y, Entry_d M p x g → Entry_d M p y g → x = y)
    (mono : ∀ p q x y, Entry_d M p x g → Entry_d M q y g → Entry_d M p q U → Entry_d M x y V)
    (compat : ∀ p q x y, Entry_d M p x g → Entry_d M q y g → Cmp_d M Q V Q x y → Cmp_d M P U P p q)
    (range : ∀ p q, Entry_d M p q g → Below_d M Q V Q q d)
    (dense : ∀ q, Below_d M Q V Q q d → ∃ p r, Entry_d M p r g ∧ Entry_d M r q V) :
    Dmap_at_d P U P Q V Q g d := by
  refine ⟨⟨total,domain,mono,compat,?_⟩,functional,range,dense⟩
  intro q hq nq p y py qy
  obtain_dep ⟨s,x,sx,xq⟩ := dense q (below_trans_l OQ dQ ⟨hq,nq,qy⟩ (range p y py))
  refine ⟨s,(domain s x sx).1,(domain s x sx).2.1,fun t w tw ts => ?_⟩
  have wx := mono t s w x tw sx ts
  have hw := (domain t w tw).2.2
  exact ⟨w,⟨hw.1,hw.2,OQ.trans w x q hw.1 (domain s x sx).2.2.1 hq wx xq⟩,OQ.refl w hw.1⟩

include z in
/-- 把首块行的编码图与 Kripke 图实际合成，保持同一个目标正锥。 -/
theorem Dmap_at_d.precompose_l {P U C S Q V f g a : M.Domain}
    (first : Dmap_d P U P C S C f) (last : Dmap_at_d C S C Q V Q g a)
    (O : Cond_order_d M Q V Q) (ha : M.mem a Q) :
    ∃ h, Dmap_at_d P U P Q V Q h a ∧
      ∀ p q, Entry_d M p q h ↔ ∃ x, Entry_d M p x f ∧ Entry_d M x q g := by
  let J := kp_pair_l (ZF.modelsKP z)
  let ρ : Env M 2 := ⟨fun i => [f,g].get i,fun _ => f⟩
  let ψ : BinarySchema 2 := {code := closedₛ .existsE (.conj
    (entry_m (.bound 2) .newest (.bound 3)) (entry_m .newest (.bound 1) (.bound 4)))}
  have sat p q : ψ.denote ρ p q ↔ ∃ x, Entry_d M p x f ∧ Entry_d M x q g := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,entry_sat_l M z.1]
    rfl
  have nz {p P : M.Domain} (hp : M.mem p P) : p ≠ P := fun eq =>
    KP.mem_irrefl_d (ZF.modelsKP z) P (eq ▸ hp)
  obtain_dep ⟨h,fn,raw⟩ := ZF.exists_setFunctionFromTo_of_denote z J ψ ρ (source := P) (target := Q)
    (by
      intro p hp
      obtain_dep ⟨x,px⟩ := first.total p hp (nz hp)
      obtain_dep ⟨q,xq⟩ := last.total x (first.domain p x px).2.1 (first.domain p x px).2.2
      exact ⟨q,(sat p q).mpr ⟨x,px,xq⟩⟩)
    (by
      intro p _ x y px py
      obtain_dep ⟨a,pa,ax⟩ := (sat p x).mp px
      obtain_dep ⟨b,pb,by'⟩ := (sat p y).mp py
      exact last.functional a x y ax ((first.functional p a b pa pb).symm ▸ by'))
    (fun p y _ h => ((sat p y).mp h).elim fun x hx => (last.domain x y hx.2).2.2.1)
  have graph p q : Entry_d M p q h ↔ ∃ x, Entry_d M p x f ∧ Entry_d M x q g :=
    (raw p q).trans ⟨fun h => (sat p q).mp h.2,fun ⟨x,px,xq⟩ =>
      ⟨(first.domain p x px).1.1,(sat p q).mpr ⟨x,px,xq⟩⟩⟩
  refine ⟨h,dmap_local_l O ha (fun p hp _ => (fn.2.2 p hp).imp fun _ h => h.2)
    (fun p q pq => ⟨fn.input_mem_of_pairMember pq,nz (fn.input_mem_of_pairMember pq),
      fn.output_mem_of_pairMember pq,nz (fn.output_mem_of_pairMember pq)⟩) fn.1.2 ?_ ?_ ?_ ?_,graph⟩
  · intro p q x y px qy pq
    obtain_dep ⟨s,ps,sx⟩ := (graph p x).mp px
    obtain_dep ⟨t,qt,ty⟩ := (graph q y).mp qy
    exact last.mono s t x y sx ty (first.mono p q s t ps qt pq)
  · intro p q x y px qy xy
    obtain_dep ⟨s,ps,sx⟩ := (graph p x).mp px
    obtain_dep ⟨t,qt,ty⟩ := (graph q y).mp qy
    exact first.compat p q s t ps qt (last.compat s t x y sx ty xy)
  · intro p q pq
    obtain_dep ⟨s,_,sq⟩ := (graph p q).mp pq
    exact last.range s q sq
  · intro q hq
    obtain_dep ⟨s,x,sx,xq⟩ := last.dense q hq
    obtain_dep ⟨p,t,pt,ts⟩ := first.dense s (last.domain s x sx).1 (last.domain s x sx).2.1
    obtain_dep ⟨y,ty⟩ := last.total t (first.domain p t pt).2.1 (first.domain p t pt).2.2
    exact ⟨p,y,(graph p y).mpr ⟨t,pt,ty⟩,
      O.trans y x q (last.domain t y ty).2.2.1 (last.domain s x sx).2.2.1 hq.1 (last.mono t s y x ty sx ts) xq⟩

end YesMetaZFC.Model.Forcing.Internal

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 对原乘积的真实单行前缀直接取得同一张首块吸收图，免去后续反复换行编码。 -/
theorem first_prefix_absorb_l {ω κ η o one Q R b A S P T : M.Domain}
    (hw : M.IsOmega ω) (card : M.IsUncountableCardinal I ω κ) (small : M.CardinalLessOrEqual I Q κ)
    (ho : M.mem o ω) (empty : ∀ x, ¬ M.mem x o) (h₁ : M.mem one ω) (succ : M.SuccessorOf one o)
    (fa : M.IsSetFunction I η) (row : Entry_d M o κ η)
    (O : Cond_order_d M Q R Q) (top : ∀ q, M.mem q Q → Entry_d M q b R) (hb : M.mem b Q)
    (stage : Fp_prefix_d Z ω η one A S)
    (pair : Prod_d Z Q R A S P T) (OP : Cond_order_d M P T P)
    {F : M.Domain → Prop} (gen : Generic_d M P T P F) :
    ∃ a f, F a ∧ Dmap_at_d A S A P T P f a := by
  let OE := stage.order_l Z
  let E := extension_l M Z P T P F
  let zE := preserves_zf_l OP Z gen
  obtain_dep ⟨G,g,j,ji,jf,jg⟩ := pair.right_extension_l Z O OE OP hb top gen
  let U := extension_l M Z A S A G
  let zU := preserves_zf_l OE Z g
  obtain_dep ⟨p,hp⟩ := g.inhabited
  obtain_dep ⟨k,ck,kf,ki⟩ := check_map_l OE Z g hp
  have kg x := (gval_check_map_l OE Z g hp k ck x (k x)).mpr rfl
  have cert := stage.last_certificate_l Z hw ho h₁ succ fa row ⟨ω,card.2⟩
  obtain_dep ⟨a,fn,onto⟩ := cert.value_l Z OE g hp k ki kf ck
  obtain_dep ⟨q,hq⟩ := gen.inhabited
  obtain_dep ⟨l,cl,lf,li⟩ := check_map_l OP Z gen hq
  have lg x := (gval_check_map_l OP Z gen hq l cl x (l x)).mpr rfl
  have eq x : j (k x) = l x := (jg x (k x) (kg x)).unique_l OP Z gen (lg x)
  have fin : E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP zE)) (j a) (j (k ω)) (j (k κ)) :=
    image_function_l j ji jf fn
  have fin' : E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP zE)) (j a) (l ω) (l κ) :=
    eq ω ▸ eq κ ▸ fin
  have onto' : E.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP zE)) (j a) (l ω) (l κ) := by
    intro y hy
    obtain ⟨v,hv,rfl⟩ := (jf (k κ) y).mp ((eq κ).symm ▸ hy)
    obtain_dep ⟨u,hu,uv⟩ := onto v hv
    exact ⟨j u,eq ω ▸ (image_member_l j ji jf).mpr hu,
      (image_entry_iff_l j ji jf (KP.exists_pair (ZF.modelsKP zU)) zE.1 u v a).mp uv⟩
  have qP := (gen.proper q hq).1
  obtain_dep ⟨s,cs,_,_⟩ := zf_check_l M Z qP ω
  obtain_dep ⟨t,ct,_,_⟩ := zf_check_l M Z qP κ
  let φ : Formula 1 2 := .existsE coll_surj_s.code.erase
  let ξ : Env E 2 := ⟨Fin.cases (l ω) (fun _ => l κ),fun _ => l κ⟩
  let ρ : Env M 2 := ⟨Fin.cases s (fun _ => t),fun _ => t⟩
  have trueF : Formula.satisfies ξ φ := (Formula.satisfies_exists_iff ξ coll_surj_s.code.erase).mpr
    ⟨j a,(Formula.satisfies_conj_iff (ξ.push (j a)) fn_body_m onto_body_m).mpr
      ⟨(Formula.satisfies_isFunctionFromTo_iff (kp_pair_l (ZF.modelsKP zE)) zE.1
        (ξ.push (j a)) .newest (.bound 1) (.bound 2)).mpr fin',
       (Formula.satisfies_isSurjectiveOnto_iff (kp_pair_l (ZF.modelsKP zE))
        (ξ.push (j a)) .newest (.bound 1) (.bound 2)).mpr onto'⟩⟩
  have vals : Env_val_d Z ρ ξ := by
    intro x
    cases x with
    | bound i => exact Fin.cases (cl ω s cs) (fun _ => cl κ t ct) i
    | free _ => exact cl κ t ct
  obtain_dep ⟨d,hd,force⟩ := (forcing_truth_l OP Z gen φ coll_surj_s.code.closed ρ ξ vals).mpr trueF
  obtain_dep ⟨c,hc,cd,cq⟩ := gen.directed d q hd hq
  have cP := (gen.proper c hc).1
  have lower : Collapses_d P T P c ω κ := ⟨q,s,t,qP,cq,cs,ct,
    (forces_regular_l OP Z φ ρ (by
      have ns := check_name_l M (check_range_l M Z) qP cs
      have nt := check_name_l M (check_range_l M Z) qP ct
      intro x
      cases x with
      | bound i => exact Fin.cases ns (fun _ => nt) i
      | free _ => exact nt)).1 d c (gen.proper d hd).1 ⟨cP,(gen.proper c hc).2,cd⟩ force⟩
  have inf : M.IsInfiniteCardinal I ω κ :=
    ⟨card.1,ZF.exists_inclusionInjection Z I (card.1.1.transitive ω card.2)⟩
  have size := stage.bound_l Z hw h₁ inf (by
    intro i x hi ix
    have io := ((succ i).mp hi).elim (fun h => (empty _ h).elim) (Z.1.eq_of_same_members _ _)
    subst i
    exact fa.2 o x κ ix row ▸ fun _ h => h)
  have psize := ZF.infinite_product_l I Z hw inf small size pair.pair
  obtain_dep ⟨C,R₀,space,OC,order⟩ := fseq_collapse_order_l Z hw κ
  obtain_dep ⟨f,last,_,_⟩ := kripke_generic_l zC OP hw card psize space OC order gen hc lower
  obtain_dep ⟨d,_,_,first⟩ := stage.first_map_l Z hw empty succ fa row space OC order
  obtain_dep ⟨Q',map,_⟩ := last.precompose_l Z first OP cP
  exact ⟨c,Q',hc,map⟩

end YesMetaZFC.Model.Forcing.Internal
