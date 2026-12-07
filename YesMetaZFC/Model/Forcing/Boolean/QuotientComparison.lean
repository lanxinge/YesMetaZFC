import YesMetaZFC.Model.Forcing.Boolean.QuotientName
import YesMetaZFC.Model.Forcing.Boolean.RegularExtension
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_QuotientCoupling
/-! # 商分解的共同条件序

条件为 (q,x)，其中 q≤c 且 q∈π(x)。它在目标布尔代数中表示 x∧i([q])。
主正则开图和伴随图都是实际集合函数，故共同条件序及比较图亦在地模型中成集。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

structure Qc_d (Q T w u A S e L V d J P N : M.Domain) : Prop where
  small : Cond_order_d M Q T w
  cone : Ropen_d Q T w u
  family : ∀ a, M.mem a A ↔ Ropen_d Q T w a ∧ M.MemberSubset a u
  order : ∀ a b, M.mem a A → M.mem b A → (Entry_d M a b S ↔ M.MemberSubset a b)
  empty : ∀ q, ¬ M.mem q e
  source : BooleanZF.Boolean_d I A S e
  target : BooleanZF.Boolean_d I L V d
  hom : BooleanZF.Bh_d I A S e L V d J
  projection : M.IsSetFunctionFromTo I P L A
  adjoint : ∀ x a, Entry_d M x a P → BooleanZF.Badj_d I A S L V J x a
  principal : M.IsSetFunctionFromTo I N u A
  graph : ∀ q a, Entry_d M q a N ↔ M.mem q u ∧ Rpr_d Q T w q a

set_predicate Qc_cond_d / qc_cond_m (Q T w c d P q x) in M using hZF.1 :=
  ⟪below_sat_l(Q, T, w, q, c) ∧ (¬ Formula.satisfies_extensionalEq_iff_eq(x, d)) ∧ (∃ a, entry_sat_l(x, a, P) ∧
    q ∈ a)⟫


include hZF

structure Qcp_d (Q T w c L V d J P N C R F : M.Domain) : Prop where
  graph : ∀ v, M.mem v C → ∃ q x, KPair_d M v q x
  conditions : ∀ q x, Entry_d M q x C ↔ Qc_cond_d Q T w c d P q x
  order : ∀ v v', Entry_d M v v' R ↔ M.mem v C ∧ M.mem v' C ∧ ∃ q x q' x',
    KPair_d M v q x ∧ KPair_d M v' q' x' ∧ Entry_d M q q' T ∧ Entry_d M x x' V
  function : M.IsSetFunctionFromTo I F C L
  values : ∀ v b, Entry_d M v b F ↔ M.mem v C ∧ ∃ q x a y,
    KPair_d M v q x ∧ Entry_d M q a N ∧ Entry_d M a y J ∧ BooleanZF.Meet_d I L V x y b

variable {Q T w u A S e L V d J P N c C R F : M.Domain}

theorem Qc_d.point_cmp_l (h : Qc_d hZF Q T w u A S e L V d J P N) {a b q}
    (ha : M.mem a A) (hb : M.mem b A) (qa : M.mem q a) (qb : M.mem q b) : Cmp_d M A S e a b := by
  obtain_dep ⟨r,hr,qr⟩ := h.principal.2.2 q (((h.family a).mp ha).2 q qa)
  have pr := ((h.graph q r).mp qr).2
  exact ⟨r,⟨hr,fun eq => h.empty q (eq ▸ pr.2.1),
    (h.order r a hr ha).mpr (pr.2.2 a ((h.family a).mp ha).1 qa)⟩,
    (h.order r b hr hb).mpr (pr.2.2 b ((h.family b).mp hb).1 qb)⟩

theorem Qc_d.conditions_l (h : Qc_d hZF Q T w u A S e L V d J P N) (c : M.Domain) :
    ∃ C R F, Qcp_d hZF Q T w c L V d J P N C R F := by
  let ρ : Env M 6 := ⟨fun i => [Q,T,w,c,d,P].get i,fun _ => Q⟩
  let φ : BinarySchema 6 := {
    code := closedₛ qc_cond_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest }
  have sat q x : φ.denote ρ q x ↔ Qc_cond_d Q T w c d P q x := readₛ qc_cond_sat_l hZF ..
  obtain_dep ⟨U,union⟩ := KP.exists_unionOfTwo (ZF.modelsKP hZF) Q L
  obtain_dep ⟨C,clean,graph⟩ := ZF.exists_setRelationOn_of_denote hZF I φ ρ U
  have conditions q x : Entry_d M q x C ↔ Qc_cond_d Q T w c d P q x := by
    apply (graph q x).trans
    rw [sat]
    refine ⟨fun hh => hh.2.2,fun hh => ?_⟩
    obtain_dep ⟨a,xa,_⟩ := hh.2.2
    exact ⟨(union q).mpr (Or.inl hh.1.1),(union x).mpr (Or.inr (h.projection.input_mem_of_pairMember xa)),hh⟩
  let η : Env M 2 := ⟨Fin.cases T (fun _ => V),fun _ => T⟩
  let ψ : BinarySchema 2 := { code := closedₛ set[4] ⟪ ∃ q, ∃ x, ∃ q', ∃ x',
    ⌜kpair_m⌝ₚ(⌜(.bound 1 : Term 4)⌝ₛ,q,x) ∧ ⌜kpair_m⌝ₚ(⌜(.newest : Term 4)⌝ₛ,q',x') ∧
    ⌜entry_m⌝ₚ(q,q',⌜(.bound 2 : Term 4)⌝ₛ) ∧ ⌜entry_m⌝ₚ(x,x',⌜(.bound 3 : Term 4)⌝ₛ)⟫ }
  have satOrder v v' : ψ.denote η v v' ↔ ∃ q x q' x', KPair_d M v q x ∧ KPair_d M v' q' x' ∧
      Entry_d M q q' T ∧ Entry_d M x x' V := by
    simp only [schema_eval,ψ,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair_sat_l M hZF.1,entry_sat_l M hZF.1,Definitional.Term.eval_weaken]
    rfl
  obtain_dep ⟨R,_,edges⟩ := ZF.exists_setRelationOn_of_denote hZF I ψ η C
  let δ : Env M 4 := ⟨fun i => [N,J,L,V].get i,fun _ => N⟩
  let χ : BinarySchema 4 := { code := closedₛ set[6] ⟪ ∃ q, ∃ x, ∃ a, ∃ y,
    ⌜kpair_m⌝ₚ(⌜(.bound 1 : Term 6)⌝ₛ,q,x) ∧ ⌜entry_m⌝ₚ(q,a,⌜(.bound 2 : Term 6)⌝ₛ) ∧
    ⌜entry_m⌝ₚ(a,y,⌜(.bound 3 : Term 6)⌝ₛ) ∧
    ⌜(BooleanZF.meet_m kpair_convention_l)⌝ₚ(⌜(.bound 4 : Term 6)⌝ₛ,⌜(.bound 5 : Term 6)⌝ₛ,x,y,⌜(.newest : Term 6)⌝ₛ)⟫ }
  have satMap v b : χ.denote δ v b ↔ ∃ q x a y, KPair_d M v q x ∧ Entry_d M q a N ∧
      Entry_d M a y J ∧ BooleanZF.Meet_d I L V x y b := by
    simp only [schema_eval,χ,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair_sat_l M hZF.1,entry_sat_l M hZF.1,BooleanZF.meet_sat_d I,Definitional.Term.eval_weaken]
    rfl
  obtain_dep ⟨F,fn,values⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I χ δ (source := C) (target := L) (fun v hv => by
    obtain_dep ⟨q,x,pair⟩ := clean.1 v hv
    obtain_dep ⟨_,_,b,xb,qb⟩ := (conditions q x).mp ⟨v,pair,hv⟩
    obtain_dep ⟨a,ha,qa⟩ := h.principal.2.2 q (((h.family b).mp (h.projection.output_mem_of_pairMember xb)).2 q qb)
    obtain_dep ⟨y,hy,ay⟩ := h.hom.function.2.2 a ha
    obtain_dep ⟨m,meet⟩ := h.target.meet x y (h.projection.input_mem_of_pairMember xb) hy
    exact ⟨m,(satMap v m).mpr ⟨q,x,a,y,pair,qa,ay,meet⟩⟩) (by
      intro v _ b b' hb hb'
      obtain_dep ⟨q,x,a,y,pair,qa,ay,meet⟩ := (satMap v b).mp hb
      obtain_dep ⟨q',x',a',y',pair',qa',ay',meet'⟩ := (satMap v b').mp hb'
      obtain_dep ⟨qq,xx⟩ := kpair_injective_l M pair pair'
      subst q' x'
      have aa := h.principal.1.2 q a a' qa qa'
      subst a'
      have yy := h.hom.function.1.2 a y y' ay ay'
      subst y'
      exact meet.unique_l I h.target.order meet') (by
      intro v b _ hb
      obtain_dep ⟨_,_,_,_,_,_,_,meet⟩ := (satMap v b).mp hb
      exact meet.1)
  exact_pack ⟨C,R,F,clean.1,conditions,fun v v' => (edges v v').trans
    (and_congr_right fun _ => and_congr_right fun _ => satOrder v v'),fn,
    fun v b => (values v b).trans (and_congr_right fun _ => satMap v b)⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_QuotientCoupling

section _merged_1_QuotientComparison
/-! # 共同条件序到原布尔代数的局部稠密映射 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))
variable {Q T w u A S e L V d J P N c C R F : M.Domain}

theorem Qcp_d.mem_l (k : Qcp_d hZF Q T w c L V d J P N C R F) {v q x} (pair : KPair_d M v q x) :
    M.mem v C ↔ Qc_cond_d Q T w c d P q x := by
  apply Iff.trans ?_ (k.conditions q x)
  exact ⟨fun hv => ⟨v,pair,hv⟩,fun ⟨t,ht,hC⟩ => kpair_unique_l M hZF.1 ht pair ▸ hC⟩

theorem Qcp_d.le_l (k : Qcp_d hZF Q T w c L V d J P N C R F) {v v' q x q' x'}
    (hv : M.mem v C) (hv' : M.mem v' C) (pair : KPair_d M v q x) (pair' : KPair_d M v' q' x') :
    Entry_d M v v' R ↔ Entry_d M q q' T ∧ Entry_d M x x' V := by
  apply (k.order v v').trans
  constructor
  · rintro ⟨_,_,r,y,r',y',ry,ry',rr,yy⟩
    obtain_dep ⟨rq,yx⟩ := kpair_injective_l M ry pair
    obtain_dep ⟨rq',yx'⟩ := kpair_injective_l M ry' pair'
    exact rq ▸ yx ▸ rq' ▸ yx' ▸ ⟨rr,yy⟩
  · exact fun h => ⟨hv,hv',q,x,q',x',pair,pair',h⟩

theorem Qcp_d.value_l (k : Qcp_d hZF Q T w c L V d J P N C R F) {v q x b}
    (pair : KPair_d M v q x) (vb : Entry_d M v b F) :
    ∃ a y, Entry_d M q a N ∧ Entry_d M a y J ∧ BooleanZF.Meet_d I L V x y b := by
  obtain_dep ⟨_,r,t,a,y,rt,ra,ay,meet⟩ := (k.values v b).mp vb
  obtain_dep ⟨rq,tx⟩ := kpair_injective_l M rt pair
  exact rq ▸ tx ▸ ⟨a,y,ra,ay,meet⟩

theorem Qcp_d.order_l (k : Qcp_d hZF Q T w c L V d J P N C R F)
    (h : Qc_d hZF Q T w u A S e L V d J P N) : Cond_order_d M C R C := by
  have typed v (hv : M.mem v C) : ∃ q x, KPair_d M v q x ∧ M.mem q Q ∧ M.mem x L := by
    obtain_dep ⟨q,x,pair⟩ := k.graph v hv
    obtain_dep ⟨hq,_,a,xa,_⟩ := (k.mem_l hZF pair).mp hv
    exact ⟨q,x,pair,hq.1,h.projection.input_mem_of_pairMember xa⟩
  refine ⟨?_,?_,?_⟩
  · intro v hv
    obtain_dep ⟨q,x,pair,hq,hx⟩ := typed v hv
    exact (k.le_l hZF hv hv pair pair).mpr ⟨h.small.refl q hq,h.target.order.refl x hx⟩
  · intro a b t ha hb ht ab bt
    obtain_dep ⟨q,x,pair,hq,hx⟩ := typed a ha
    obtain_dep ⟨q',x',pair',hq',hx'⟩ := typed b hb
    obtain_dep ⟨q'',x'',pair'',hq'',hx''⟩ := typed t ht
    have h₁ := (k.le_l hZF ha hb pair pair').mp ab
    have h₂ := (k.le_l hZF hb ht pair' pair'').mp bt
    exact (k.le_l hZF ha ht pair pair'').mpr
      ⟨h.small.trans q q' q'' hq hq' hq'' h₁.1 h₂.1,h.target.order.trans x x' x'' hx hx' hx'' h₁.2 h₂.2⟩
  · intro v _ vc
    exact (KP.mem_irrefl_d (ZF.modelsKP hZF) C ((k.order v C).mp vc).2.1).elim

theorem Qc_d.refine_l (h : Qc_d hZF Q T w u A S e L V d J P N) {x q a y}
    (hx : M.mem x L) (nz : x ≠ d) (qa : Entry_d M q a N) (ay : Entry_d M a y J) (xy : Entry_d M x y V) :
    ∃ r b, Below_d M Q T w r q ∧ Entry_d M x b P ∧ M.mem r b := by
  obtain_dep ⟨b,hb,xb⟩ := h.projection.2.2 x hx
  have ba := ((h.adjoint x b xb).2.2 a y ay).mp xy
  have sub := (h.order b a hb (h.hom.function.input_mem_of_pairMember ay)).mp ba
  have nonempty : ∃ t, M.mem t b := by
    apply Classical.byContradiction
    intro no
    exact (h.adjoint x b xb).positive_l I h.source h.target h.hom.zero nz
      (hZF.1.eq_of_same_members b e (fun t => ⟨fun ht => (no ⟨t,ht⟩).elim,fun ht => (h.empty t ht).elim⟩))
  obtain_dep ⟨t,tb⟩ := nonempty
  have pos := ((h.family b).mp hb).1.1 t tb
  obtain_dep ⟨r,rt,rq⟩ := ((h.graph q a).mp qa).2.dense_l hZF h.small (sub t tb) t (below_refl_l h.small pos.1 pos.2)
  exact ⟨r,b,⟨rt.1,rt.2.1,rq⟩,xb,((h.family b).mp hb).1.2.1 t r pos.1 rt tb⟩

theorem Qcp_d.mono_l (k : Qcp_d hZF Q T w c L V d J P N C R F)
    (h : Qc_d hZF Q T w u A S e L V d J P N) {v v' b b'}
    (vb : Entry_d M v b F) (vb' : Entry_d M v' b' F) (vv' : Entry_d M v v' R) : Entry_d M b b' V := by
  have hv := k.function.input_mem_of_pairMember vb
  have hv' := k.function.input_mem_of_pairMember vb'
  obtain_dep ⟨q,x,pair⟩ := k.graph v hv
  obtain_dep ⟨q',x',pair'⟩ := k.graph v' hv'
  obtain_dep ⟨a,y,qa,ay,meet⟩ := k.value_l hZF pair vb
  obtain_dep ⟨a',y',qa',ay',meet'⟩ := k.value_l hZF pair' vb'
  have coord := (k.le_l hZF hv hv' pair pair').mp vv'
  have hq := ((h.graph q a).mp qa).2
  have hq' := ((h.graph q' a').mp qa').2
  have aa := (h.order a a' (h.principal.output_mem_of_pairMember qa) (h.principal.output_mem_of_pairMember qa')).mpr
    (hq.mono_l hq' ⟨(hq.1.1 q hq.2.1).1,(hq.1.1 q hq.2.1).2,coord.1⟩)
  have yy := h.hom.mono_l I h.source h.target ay ay' aa
  obtain_dep ⟨_,_,b₀,xb,_⟩ := (k.mem_l hZF pair).mp hv
  obtain_dep ⟨_,_,b₁,xb',_⟩ := (k.mem_l hZF pair').mp hv'
  exact meet.mono_l I h.target.order (h.projection.input_mem_of_pairMember xb)
    (h.hom.function.output_mem_of_pairMember ay) (h.projection.input_mem_of_pairMember xb')
    (h.hom.function.output_mem_of_pairMember ay') meet' coord.2 yy

theorem Qcp_d.dense_l (k : Qcp_d hZF Q T w c L V d J P N C R F)
    (h : Qc_d hZF Q T w u A S e L V d J P N) {a y x}
    (ca : Entry_d M c a N) (ay : Entry_d M a y J) (hx : M.mem x L) (nz : x ≠ d) (xy : Entry_d M x y V) :
    ∃ v b, Entry_d M v b F ∧ Entry_d M b x V := by
  obtain_dep ⟨q,b,hq,xb,qb⟩ := h.refine_l hZF hx nz ca ay xy
  obtain_dep ⟨v,pair⟩ := (I).total q x
  have hv := (k.mem_l hZF pair).mpr ⟨hq,nz,b,xb,qb⟩
  obtain_dep ⟨m,_,vm⟩ := k.function.2.2 v hv
  obtain_dep ⟨_,_,_,_,meet⟩ := k.value_l hZF pair vm
  exact ⟨v,m,vm,(BooleanZF.meet_bounds_d I h.target.order meet).1⟩

theorem Qcp_d.support_l (k : Qcp_d hZF Q T w c L V d J P N C R F)
    (h : Qc_d hZF Q T w u A S e L V d J P N) {a y v b}
    (ca : Entry_d M c a N) (ay : Entry_d M a y J) (vb : Entry_d M v b F) : Entry_d M b y V := by
  obtain_dep ⟨q,x,pair⟩ := k.graph v (k.function.input_mem_of_pairMember vb)
  obtain_dep ⟨hq,_,_⟩ := (k.mem_l hZF pair).mp (k.function.input_mem_of_pairMember vb)
  obtain_dep ⟨a',y',qa,ay',meet⟩ := k.value_l hZF pair vb
  have aa := (h.order a' a (h.principal.output_mem_of_pairMember qa) (h.principal.output_mem_of_pairMember ca)).mpr
    (((h.graph q a').mp qa).2.mono_l ((h.graph c a).mp ca).2 hq)
  exact h.target.order.trans b y' y meet.1 (h.hom.function.output_mem_of_pairMember ay')
    (h.hom.function.output_mem_of_pairMember ay) (BooleanZF.meet_bounds_d I h.target.order meet).2
    (h.hom.mono_l I h.source h.target ay' ay aa)

theorem Qcp_d.regular_l (k : Qcp_d hZF Q T w c L V d J P N C R F)
    (h : Qc_d hZF Q T w u A S e L V d J P N) {a y}
    (ca : Entry_d M c a N) (ay : Entry_d M a y J) : Reg_map_d M C R C L V d F := by
  have domain v b (vb : Entry_d M v b F) : M.mem v C ∧ v ≠ C ∧ M.mem b L ∧ b ≠ d := by
    have hv := k.function.input_mem_of_pairMember vb
    obtain_dep ⟨q,x,pair⟩ := k.graph v hv
    obtain_dep ⟨_,_,t,xt,qt⟩ := (k.mem_l hZF pair).mp hv
    obtain_dep ⟨r,s,qr,rs,meet⟩ := k.value_l hZF pair vb
    have cmp := h.point_cmp_l hZF (h.projection.output_mem_of_pairMember xt) (h.principal.output_mem_of_pairMember qr)
      qt ((h.graph q r).mp qr).2.2.1
    have nz := (boolean_cmp_meet_l hZF h.target meet).mp ((badj_cmp_l hZF h.source h.target h.hom (h.adjoint x t xt) rs).mpr cmp)
    exact ⟨hv,fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) C (eq ▸ hv),meet.1,nz⟩
  refine ⟨fun v hv _ => (k.function.2.2 v hv).imp fun b hb => hb.2,domain,
    fun _ _ _ _ => k.mono_l hZF h,?_,?_⟩
  · intro v v' b b' vb vb' cmp
    have hv := (domain v b vb).1
    have hv' := (domain v' b' vb').1
    obtain_dep ⟨q,x,pair⟩ := k.graph v hv
    obtain_dep ⟨q',x',pair'⟩ := k.graph v' hv'
    have hx : M.mem x L := by
      obtain_dep ⟨_,_,a,xa,_⟩ := (k.mem_l hZF pair).mp hv
      exact h.projection.input_mem_of_pairMember xa
    have hx' : M.mem x' L := by
      obtain_dep ⟨_,_,a,xa,_⟩ := (k.mem_l hZF pair').mp hv'
      exact h.projection.input_mem_of_pairMember xa
    obtain_dep ⟨r,s,qr,rs,meet⟩ := k.value_l hZF pair vb
    obtain_dep ⟨r',s',qr',rs',meet'⟩ := k.value_l hZF pair' vb'
    obtain_dep ⟨z,hz,zb'⟩ := cmp
    have bounds := BooleanZF.meet_bounds_d I h.target.order meet
    have bounds' := BooleanZF.meet_bounds_d I h.target.order meet'
    have zs := h.target.order.trans z b s hz.1 meet.1 (h.hom.function.output_mem_of_pairMember rs) hz.2.2 bounds.2
    obtain_dep ⟨t,a,ht,za,ta⟩ := h.refine_l hZF hz.1 hz.2.1 qr rs zs
    have zs' := h.target.order.trans z b' s' hz.1 meet'.1 (h.hom.function.output_mem_of_pairMember rs') zb' bounds'.2
    have ar' := ((h.adjoint z a za).2.2 r' s' rs').mp zs'
    have tr' := (h.order a r' (h.projection.output_mem_of_pairMember za) (h.principal.output_mem_of_pairMember qr')).mp ar' t ta
    obtain_dep ⟨t',tt',tq'⟩ := ((h.graph q' r').mp qr').2.dense_l hZF h.small tr' t (below_refl_l h.small ht.1 ht.2.1)
    have tq := h.small.trans t' t q tt'.1 ht.1 ((k.mem_l hZF pair).mp hv).1.1 tt'.2.2 ht.2.2
    have tc := h.small.trans t' q c tt'.1 ((k.mem_l hZF pair).mp hv).1.1
      (h.cone.1 c (h.principal.input_mem_of_pairMember ca)).1 tq ((k.mem_l hZF pair).mp hv).1.2.2
    have t'a := ((h.family a).mp (h.projection.output_mem_of_pairMember za)).1.2.1 t t' ht.1 tt' ta
    obtain_dep ⟨v'',pair''⟩ := (I).total t' z
    have hv'' := (k.mem_l hZF pair'').mpr ⟨⟨tt'.1,tt'.2.1,tc⟩,hz.2.1,a,za,t'a⟩
    refine ⟨v'',⟨hv'',fun eq => KP.mem_irrefl_d (ZF.modelsKP hZF) C (eq ▸ hv''),
      (k.le_l hZF hv'' hv pair'' pair).mpr ⟨tq,?_⟩⟩,(k.le_l hZF hv'' hv' pair'' pair').mpr ⟨tq',?_⟩⟩
    · exact h.target.order.trans z b x hz.1 meet.1 hx hz.2.2 bounds.1
    · exact h.target.order.trans z b' x' hz.1 meet'.1 hx' zb' bounds'.1
  · intro x hx nz v b vb xb
    have xy := h.target.order.trans x b y hx (domain v b vb).2.2.1 (h.hom.function.output_mem_of_pairMember ay)
      xb (k.support_l hZF h ca ay vb)
    obtain_dep ⟨r,s,rs,sx⟩ := k.dense_l hZF h ca ay hx nz xy
    have hr := domain r s rs
    refine ⟨r,hr.1,hr.2.1,fun t z tz tr => ?_⟩
    have ht := domain t z tz
    exact ⟨z,⟨ht.2.2.1,ht.2.2.2,h.target.order.trans z s x ht.2.2.1 hr.2.2.1 hx
      (k.mono_l hZF h tz rs tr) sx⟩,h.target.order.refl z ht.2.2.1⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_QuotientComparison
