import YesMetaZFC.SetTheory.Stationary.CountableStagePool
import YesMetaZFC.Model.Forcing.Collapse.ProductRealCollapse

/-! # 共同塌缩的实际有限前缀条件与加强关系 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}}

variable (hZF : M.Models ZF) in
/-- 地面图的条目依次保留长度、条件域、顺序和旧稠密集的幂集界。 -/
private set_predicate Cc_prefix_code_d / cc_prefix_code_m (w a n x) in M using hZF, hZF.1 :=
  ⟪∃ C S b D y z, fp_stage_sat_l(w, a, n, C, S, b) ∧ Formula.satisfies_isPowerSet_iff(D, C) ∧
    kpair0_sat_l(x, n, y) ∧ kpair0_sat_l(y, C, z) ∧ kpair0_sat_l(z, S, D)⟫

private theorem cc_prefix_chart_l (z : M.Models ZF) {ω η P R L : M.Domain}
    (hw : M.IsOmega ω) (fa : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) η ω L)
    (product : Fp_product_d z ω η P R) :
    ∃ J, ∀ x, M.mem x J ↔ ∃ n C S b D y t, M.mem n ω ∧ Fp_stage_d z ω η n C S b ∧
      M.IsPowerSetOf D C ∧ KPair_d M x n y ∧ KPair_d M y C t ∧ KPair_d M t S D := by
  let I := kp_pair_l (ZF.modelsKP z)
  let σ : Env M 2 := ⟨fun i => [ω,η].get i,fun _ => ω⟩
  let φ : BinarySchema 2 := { code := closedₛ cc_prefix_code_m (.bound 2) (.bound 3) (.bound 1) .newest }
  have sat n x : φ.denote σ n x ↔ ∃ C S b D y t, Fp_stage_d z ω η n C S b ∧
      M.IsPowerSetOf D C ∧ KPair_d M x n y ∧ KPair_d M y C t ∧ KPair_d M t S D := by
    simp only [φ,cc_prefix_code_m,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      fp_stage_sat_l z,Formula.satisfies_isPowerSet_iff,kpair0_sat_l z.1,Definitional.Term.eval_weaken]
    rfl
  obtain ⟨J,read⟩ := ZF.exists_functionalImageOn z φ σ ω (by
    intro n hn
    obtain_dep ⟨C,S,b,stage⟩ := product.stage_l z hw hn fa
    obtain_dep ⟨D,power⟩ := ZF.exists_powerSet z C
    obtain ⟨t,p₀⟩ := I.total S D
    obtain ⟨y,p₁⟩ := I.total C t
    obtain ⟨x,p₂⟩ := I.total n y
    exact ⟨x,(sat n x).mpr ⟨C,S,b,D,y,t,stage,power,p₂,p₁,p₀⟩⟩) (by
      intro n _ x x' hx hx'
      obtain_dep ⟨C,S,b,D,y,t,stage,power,p₂,p₁,p₀⟩ := (sat n x).mp hx
      obtain_dep ⟨C',S',b',D',y',t',stage',power',q₂,q₁,q₀⟩ := (sat n x').mp hx'
      obtain ⟨rfl,rfl,rfl⟩ := stage.unique_l z stage'
      have eq := z.1.eq_of_same_members D D' (fun a => (power a).trans (power' a).symm)
      subst D'
      obtain rfl := I.unique p₀ q₀
      obtain rfl := I.unique p₁ q₁
      exact I.unique p₂ q₂)
  refine ⟨J,fun x => (read x).trans ⟨?_,?_⟩⟩
  · rintro ⟨n,hn,hx⟩
    obtain_dep ⟨C,S,b,D,y,t,stage,power,p₂,p₁,p₀⟩ := (sat n x).mp hx
    exact_pack ⟨n,C,S,b,D,y,t,hn,stage,power,p₂,p₁,p₀⟩
  · rintro ⟨n,C,S,b,D,y,t,hn,stage,power,p₂,p₁,p₀⟩
    exact ⟨n,hn,(sat n x).mpr ⟨C,S,b,D,y,t,stage,power,p₂,p₁,p₀⟩⟩

private set_predicate Cc_accept_d / cc_accept_m (J x) in M :=
  ⟪∃ v ∈ J, ∃ n h y C t S D, kpair0_sat_l(x, n, h) ∧ kpair0_sat_l(v, n, y) ∧
    kpair0_sat_l(y, C, t) ∧ kpair0_sat_l(t, S, D) ∧ gset_sat_l(C, S, C, D, h)⟫

variable (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}

/-- 条件是实际低塔扩张中出现的地面泛型有限前缀滤子。 -/
noncomputable def Cc_cond_d (e : M.Domain → E.Domain) (G : M.Domain → Prop) (ω η B : M.Domain) (x : E.Domain)
    : Prop :=
  ∃ (n C S b D : M.Domain) (H : E.Domain),
    M.mem n ω ∧ Fp_stage_d Z ω η n C S b ∧ M.IsPowerSetOf D C ∧ KPair_d E x (e n) H ∧
      Gset_d (e C) (e S) (e C) (e D) H ∧ ∃ s : Cr_stage_m Z ω η, Ct_subset_at_d Z e G s B H

theorem cc_carrier_l (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
    (z : E.Models ZF) (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {H : E.Domain} (readH : ∀ x, E.mem x H ↔ ∃ p, G p ∧ e p = x)
    {B T : M.Domain} (product : Fp_product_d Z ω η B T) :
    ∃ J S, (∀ v, E.mem v J ↔ ∃ (n C S b D : M.Domain) (y t : E.Domain),
      M.mem n ω ∧ Fp_stage_d Z ω η n C S b ∧ M.IsPowerSetOf D C ∧
        KPair_d E v (e n) y ∧ KPair_d E y (e C) t ∧ KPair_d E t (e S) (e D)) ∧
      ∀ x, E.mem x S ↔ Cc_cond_d hZFC e G ω η B x := by
  obtain_dep ⟨J,old⟩ := cc_prefix_chart_l Z h.omega h.heights product
  obtain_dep ⟨Y,vals⟩ := cr_subset_pool_l hZFC h z e inj full readH B
  obtain_dep ⟨Q,pairs⟩ := ZF.exists_cartesianProduct z (kp_pair_l (ZF.modelsKP z)) (e ω) Y
  let σ : Env E 1 := ⟨fun _ => e J,fun _ => e J⟩
  let φ : UnarySchema 1 := { code := closedₛ cc_accept_m (.bound 1) .newest }
  have chart v : E.mem v (e J) ↔ ∃ (n C S b D : M.Domain) (y t : E.Domain),
      M.mem n ω ∧ Fp_stage_d Z ω η n C S b ∧ M.IsPowerSetOf D C ∧
        KPair_d E v (e n) y ∧ KPair_d E y (e C) t ∧ KPair_d E t (e S) (e D) := by
    constructor
    · intro hv
      obtain ⟨v₀,hv₀,rfl⟩ := (full J v).mp hv
      obtain_dep ⟨n,C,S,b,D,y,t,hn,hs,hD,p₂,p₁,p₀⟩ := (old v₀).mp hv₀
      exact_pack ⟨n,C,S,b,D,e y,e t,hn,hs,hD,image_kpair_l e full p₂,image_kpair_l e full p₁,image_kpair_l e full p₀⟩
    · rintro ⟨n,C,S,b,D,y,t,hn,hs,hD,p₂,p₁,p₀⟩
      obtain ⟨t₀,q₀⟩ := (I).total S D
      obtain ⟨y₀,q₁⟩ := (I).total C t₀
      obtain ⟨v₀,q₂⟩ := (I).total n y₀
      obtain rfl := kpair_unique_l E z.1 p₀ (image_kpair_l e full q₀)
      obtain rfl := kpair_unique_l E z.1 p₁ (image_kpair_l e full q₁)
      obtain rfl := kpair_unique_l E z.1 p₂ (image_kpair_l e full q₂)
      exact (image_member_l e inj full).mpr ((old v₀).mpr ⟨n,C,S,b,D,y₀,t₀,hn,hs,hD,q₂,q₁,q₀⟩)
  have sat x : φ.denote σ x ↔ ∃ v, E.mem v (e J) ∧ ∃ n H y C t S D,
      KPair_d E x n H ∧ KPair_d E v n y ∧ KPair_d E y C t ∧ KPair_d E t S D ∧ Gset_d C S C D H := by
    simp only [φ,cc_accept_m,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff,kpair0_sat_l z.1,gset_sat_l z.1,Definitional.Term.eval_weaken]
    rfl
  obtain_dep ⟨S,sep⟩ := ZF.separation_exists_d z φ σ Q
  refine ⟨e J,S,chart,fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain_dep ⟨_,_,H₀,hH₀,pair⟩ := (pairs x).mp ((sep x).mp hx).1
    obtain_dep ⟨v,hv,n,H,y,C,t,S,D,pair',p₂,p₁,p₀,g⟩ := (sat x).mp ((sep x).mp hx).2
    obtain ⟨_,rfl⟩ := kpair_injective_l E pair pair'
    obtain_dep ⟨n₀,C₀,S₀,b,D₀,y₀,t₀,hn,stage,power,q₂,q₁,q₀⟩ := (chart v).mp hv
    obtain ⟨rfl,rfl⟩ := kpair_injective_l E p₂ q₂
    obtain ⟨rfl,rfl⟩ := kpair_injective_l E p₁ q₁
    obtain ⟨rfl,rfl⟩ := kpair_injective_l E p₀ q₀
    exact_pack ⟨n₀,C₀,S₀,b,D₀,H₀,hn,stage,power,pair',g,(vals _).mp hH₀⟩
  · rintro ⟨n,C,S,b,D,H,hn,stage,power,pair,g,low⟩
    let j := kp_pair_l (ZF.modelsKP z)
    obtain ⟨t,p₀⟩ := j.total (e S) (e D)
    obtain ⟨y,p₁⟩ := j.total (e C) t
    obtain ⟨v,p₂⟩ := j.total (e n) y
    exact (sep x).mpr ⟨(pairs x).mpr ⟨e n,(image_member_l e inj full).mpr hn,H,(vals _).mpr low,pair⟩,
      (sat x).mpr ⟨v,(chart v).mpr ⟨n,C,S,b,D,y,t,hn,stage,power,p₂,p₁,p₀⟩,e n,H,y,e C,t,e S,e D,pair,p₂,p₁,p₀,g⟩⟩

private set_predicate Cc_order_d / cc_order_m (J T p q) in M :=
  ⟪∃ m K n H, kpair0_sat_l(p, m, K) ∧ kpair0_sat_l(q, n, H) ∧ n ⊆ m ∧
    (∃ v ∈ J, ∃ y C t, kpair0_sat_l(v, n, y) ∧ kpair0_sat_l(y, C, t) ∧ fp_filter_project_sat_l(C, T, K, H))⟫

private theorem cc_gset_reflect_l {P : Structure} (zP : P.Models ZF) (z : E.Models ZF)
    (v : P.Domain → E.Domain) (vi : Function.Injective v)
    (vf : ∀ a x, E.mem x (v a) ↔ ∃ b, P.mem b a ∧ v b = x) {B R b D H : P.Domain}
    (g : Gset_d (v B) (v R) (v b) (v D) (v H)) : Gset_d B R b D H := by
  have em {x y} : E.mem (v x) (v y) ↔ P.mem x y := image_member_l v vi vf
  have en := image_entry_iff_l v vi vf (KP.exists_pair (ZF.modelsKP zP)) z.1
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p hp
    have h := g.proper (v p) (em.mpr hp)
    exact ⟨em.mp h.1,fun eq => h.2 (congrArg v eq)⟩
  · obtain_dep ⟨x,hx⟩ := g.inhabited
    obtain_dep ⟨p,hp,_⟩ := (vf H x).mp hx
    exact ⟨p,hp⟩
  · intro p q hp hq pq
    exact em.mp (g.upward _ _ (em.mpr hp) (em.mpr hq) ((en _ _ _).mp pq))
  · intro p q hp hq
    obtain_dep ⟨r,hr,rp,rq⟩ := g.directed _ _ (em.mpr hp) (em.mpr hq)
    obtain ⟨s,hs,rfl⟩ := (vf H r).mp hr
    exact ⟨s,hs,(en _ _ _).mpr rp,(en _ _ _).mpr rq⟩
  · intro p hp U hU dense
    obtain_dep ⟨r,hr,rU⟩ := g.meets (v p) (em.mpr hp) (v U) (em.mpr hU)
      ((image_dense_set_l zP z.1 v vi vf).mpr dense)
    obtain ⟨s,hs,rfl⟩ := (vf H r).mp hr
    exact ⟨s,hs,em.mp rU⟩

/-- 共同强迫的载体、原条件序及逐前缀的加强方程。 -/
structure Cc_poset_d (e : M.Domain → E.Domain) (G : M.Domain → Prop)
    (ω η B T : M.Domain) (S V : E.Domain) : Prop where
  conditions : ∀ x, E.mem x S ↔ Cc_cond_d hZFC e G ω η B x
  order : Cond_order_d E S V S
  edges : ∀ p q, Entry_d E p q V ↔ E.mem p S ∧ E.mem q S ∧
    ∃ (m n C S₀ b : M.Domain) (K H : E.Domain),
      KPair_d E p (e m) K ∧ KPair_d E q (e n) H ∧ M.MemberSubset n m ∧
      Fp_stage_d Z ω η n C S₀ b ∧ Fp_filter_project_d (e C) (e T) K H
  relation : ∀ p, E.mem p V → ∃ a b, KPair_d E p a b

/-- 用有界名字池和旧前缀图在 P 中重建共同偏序，载体及加强图与外层逐字相同。 -/
theorem cc_poset_in_p_l (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
    (z : E.Models ZF) (e : M.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {B T : M.Domain} (product : Fp_product_d Z ω η B T)
    (wW : M.mem ω W) (bW : M.mem B W) (tW : M.mem T W) (lim : M.IsLimitOrdinal m)
    {V S O : E.Domain} (poset : Cc_poset_d hZFC e G ω η B T S O)
    (tr : E.TransitiveSet V) (fixed : E.MemberSubset (e W) V)
    {nv : Nonempty {x // E.mem x V}} (zV : (rt_model_l V nv).Models ZF)
    (trace : ∀ Q, M.mem Q W → ∃ H, E.mem H V ∧ ∀ x, E.mem x H ↔ ∃ p, M.mem p Q ∧ G p ∧ e p = x) :
    E.mem S V ∧ E.mem O V := by
  let P₀ := rt_model_l V nv
  let v : P₀.Domain → E.Domain := Subtype.val
  let I₀ := kp_pair_l (ZF.modelsKP zV)
  have vi : Function.Injective v := fun _ _ eq => Subtype.ext eq
  have vf (a : P₀.Domain) x : E.mem x (v a) ↔ ∃ b, P₀.mem b a ∧ v b = x :=
    ⟨fun hx => ⟨⟨x,tr a.val a.property x hx⟩,hx,rfl⟩,fun ⟨b,hb,eq⟩ => eq ▸ hb⟩
  have ep {p a b : P₀.Domain} : KPair_d P₀ p a b ↔ KPair_d E (v p) (v a) (v b) :=
    image_kpair_iff_l (ZF.modelsKP zV) z.1 v vi vf
  have ee := image_entry_iff_l v vi vf (KP.exists_pair (ZF.modelsKP zV)) z.1
  have eM {a b} : E.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  let put (x : M.Domain) (hx : M.mem x W) : P₀.Domain := ⟨e x,fixed _ (eM.mpr hx)⟩
  obtain_dep ⟨Y,YV,ys⟩ := cr_subset_pool_in_p_l hZFC h z e ei ef wW bW lim tr fixed zV trace
  obtain_dep ⟨J,chart⟩ := cc_prefix_chart_l Z h.omega h.heights product
  obtain_dep ⟨D,pow⟩ := ZF.exists_powerSet Z B
  obtain ⟨T₀,prod₀⟩ := ZF.exists_cartesianProduct Z I B B
  obtain ⟨T₁,pow₁⟩ := ZF.exists_powerSet Z T₀
  obtain ⟨D₀,pow₀⟩ := ZF.exists_powerSet Z D
  obtain_dep ⟨X,prodX⟩ := ZF.exists_cartesianProduct Z I T₁ D₀
  obtain ⟨Z₀,prodZ⟩ := ZF.exists_cartesianProduct Z I D X
  obtain ⟨J₀,prodJ⟩ := ZF.exists_cartesianProduct Z I ω Z₀
  have dW := v_power_mem_l I h.rank lim bW pow
  have hT := v_power_mem_l I h.rank lim (ZF.v_product_mem_l I Z h.rank lim bW bW prod₀) pow₁
  have hX := ZF.v_product_mem_l I Z h.rank lim hT (v_power_mem_l I h.rank lim dW pow₀) prodX
  have hZ := ZF.v_product_mem_l I Z h.rank lim dW hX prodZ
  have jW := v_subset_mem_l I h.rank (ZF.v_product_mem_l I Z h.rank lim wW hZ prodJ) (fun p hp => by
    obtain_dep ⟨n,C,R',b,D',y,t,hn,stage,pow',pn,cy,rt⟩ := (chart p).mp hp
    have sub : M.MemberSubset C B := fun p hp => (product.conditions p).mpr ⟨n,hn,(stage.stage.conditions p).mp hp⟩
    have rT : M.mem R' T₁ := (pow₁ _).mpr fun p hp => by
      obtain_dep ⟨x,y,pair⟩ := stage.relation p hp
      obtain_dep ⟨hx,hy,_⟩ := (stage.stage.order x y).mp ⟨p,pair,hp⟩
      exact (prod₀ p).mpr ⟨x,sub x hx,y,sub y hy,pair⟩
    have cD := (pow C).mpr sub
    have dD := (pow₀ D').mpr (fun x hx => (pow x).mpr (fun y hy => sub y ((pow' x).mp hx y hy)))
    exact (prodJ p).mpr ⟨n,hn,y,(prodZ y).mpr ⟨C,cD,t,(prodX t).mpr ⟨R',rT,D',dD,rt⟩,cy⟩,pn⟩)
  let j := put J jW
  let k := put T tW
  let w := put ω wW
  let y : P₀.Domain := ⟨Y,YV⟩
  have data {p n x C t R D : E.Domain} (hp : E.mem p (e J))
      (pn : KPair_d E p n x) (xc : KPair_d E x C t) (td : KPair_d E t R D) :
      E.mem n V ∧ E.mem x V ∧ E.mem C V ∧ E.mem t V ∧ E.mem R V ∧ E.mem D V := by
    obtain_dep ⟨hn,hx⟩ := pn.mem_l E tr (tr _ j.property _ hp)
    obtain_dep ⟨hc,ht⟩ := xc.mem_l E tr hx
    obtain_dep ⟨hr,hd⟩ := td.mem_l E tr ht
    exact_pack ⟨hn,hx,hc,ht,hr,hd⟩
  have old p : E.mem p (e J) ↔ ∃ (n C R b D : M.Domain) (x t : E.Domain),
      M.mem n ω ∧ Fp_stage_d Z ω η n C R b ∧ M.IsPowerSetOf D C ∧
        KPair_d E p (e n) x ∧ KPair_d E x (e C) t ∧ KPair_d E t (e R) (e D) := by
    constructor
    · intro hp
      obtain ⟨p,hp₀,rfl⟩ := (ef J p).mp hp
      obtain_dep ⟨n,C,R,b,D,x,t,hn,stage,pow,pn,xc,td⟩ := (chart p).mp hp₀
      exact_pack ⟨n,C,R,b,D,e x,e t,hn,stage,pow,image_kpair_l e ef pn,image_kpair_l e ef xc,image_kpair_l e ef td⟩
    · rintro ⟨n,C,R,b,D,x,t,hn,stage,pow,pn,xc,td⟩
      obtain_dep ⟨t',ht⟩ := (I).total R D
      obtain_dep ⟨x',hx⟩ := (I).total C t'
      obtain_dep ⟨p',hp⟩ := (I).total n x'
      obtain rfl := kpair_unique_l E z.1 td (image_kpair_l e ef ht)
      obtain rfl := kpair_unique_l E z.1 xc (image_kpair_l e ef hx)
      obtain rfl := kpair_unique_l E z.1 pn (image_kpair_l e ef hp)
      exact eM.mpr ((chart p').mpr ⟨n,C,R,b,D,x',t',hn,stage,pow,hp,hx,ht⟩)
  obtain ⟨X₀,px⟩ := ZF.exists_cartesianProduct zV I₀ w y
  let φ : UnarySchema 1 := { code := closedₛ cc_accept_m (.bound 1) .newest }
  let σ : Env P₀ 1 := ⟨fun _ => j,fun _ => j⟩
  have sat p : φ.denote σ p ↔ ∃ u : P₀.Domain, P₀.mem u j ∧ ∃ (n H x C t R D : P₀.Domain),
      KPair_d P₀ p n H ∧ KPair_d P₀ u n x ∧ KPair_d P₀ x C t ∧ KPair_d P₀ t R D ∧ Gset_d C R C D H := by
    simp only [φ,cc_accept_m,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff,kpair0_sat_l zV.1,gset_sat_l zV.1,Definitional.Term.eval_weaken]
    rfl
  obtain_dep ⟨S',ss⟩ := ZF.separation_exists_d zV φ σ X₀
  have pxE := image_product_l (hEN := z.1) (hPN := KP.exists_pair (ZF.modelsKP z)) v vi vf px
  have sEq : v S' = S := z.1.eq_of_same_members _ _ fun p => by
    constructor
    · intro hp
      let p₀ : P₀.Domain := ⟨p,tr _ S'.property p hp⟩
      obtain ⟨pX,hpφ⟩ := (ss p₀).mp hp
      obtain_dep ⟨u,hu,n,H,x,C,t,R,D,pn,un,xc,td,g⟩ := (sat p₀).mp hpφ
      obtain_dep ⟨_,_,H',hy,ph⟩ := (px p₀).mp pX
      obtain ⟨_,rfl⟩ := kpair_injective_l P₀ pn ph
      obtain_dep ⟨n',C',R',b,D',x',t',hn,stage,pow,u',x'',t''⟩ := (old (v u)).mp hu
      obtain_dep ⟨en,ex⟩ := kpair_injective_l E (ep.mp un) u'
      obtain_dep ⟨ec,et⟩ := kpair_injective_l E (ex ▸ ep.mp xc) x''
      obtain_dep ⟨er,ed⟩ := kpair_injective_l E (et ▸ ep.mp td) t''
      have gg := Gset_d.image_l zV z.1 v vi vf g
      exact (poset.conditions p).mpr ⟨n',C',R',b,D',v H,hn,stage,pow,en ▸ ep.mp pn,
        ec ▸ er ▸ ed ▸ gg,(ys _).mp hy⟩
    · intro hp
      obtain_dep ⟨n,C,R,b,D,H,hn,stage,pow,pn,g,low⟩ := (poset.conditions p).mp hp
      obtain_dep ⟨t,td⟩ := (kp_pair_l (ZF.modelsKP z)).total (e R) (e D)
      obtain_dep ⟨x,xc⟩ := (kp_pair_l (ZF.modelsKP z)).total (e C) t
      obtain_dep ⟨u,un⟩ := (kp_pair_l (ZF.modelsKP z)).total (e n) x
      have uj := (old u).mpr ⟨n,C,R,b,D,x,t,hn,stage,pow,un,xc,td⟩
      obtain_dep ⟨nV,xV,cV,tV,rV,dV⟩ := data uj un xc td
      have Hy := (ys H).mpr low
      have pX := (pxE p).mpr ⟨e n,eM.mpr hn,H,Hy,pn⟩
      let p₀ : P₀.Domain := ⟨p,tr _ X₀.property p pX⟩
      let H₀ : P₀.Domain := ⟨H,tr _ YV H Hy⟩
      have inner := (sat p₀).mpr ⟨⟨u,tr _ j.property u uj⟩,uj,⟨e n,nV⟩,H₀,⟨x,xV⟩,⟨e C,cV⟩,⟨t,tV⟩,
        ⟨e R,rV⟩,⟨e D,dV⟩,ep.mpr pn,ep.mpr un,ep.mpr xc,ep.mpr td,cc_gset_reflect_l zV z v vi vf g⟩
      exact (ss p₀).mpr ⟨pX,inner⟩
  have sV : E.mem S V := sEq ▸ (show E.mem (v S') V from S'.property)
  -- 加强图的见证只来自已编码的前缀和两项条件的分量。
  let ψ : BinarySchema 2 := { code := closedₛ cc_order_m (.bound 2) (.bound 3) (.bound 1) .newest }
  let τ : Env P₀ 2 := ⟨fun i => [j,k].get i,fun _ => j⟩
  have test p q : ψ.denote τ p q ↔ ∃ m K n H : P₀.Domain,
      KPair_d P₀ p m K ∧ KPair_d P₀ q n H ∧ P₀.MemberSubset n m ∧ ∃ u, P₀.mem u j ∧
        ∃ x C t, KPair_d P₀ u n x ∧ KPair_d P₀ x C t ∧ Fp_filter_project_d C k K H := by
    simp only [ψ,cc_order_m,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff,kpair0_sat_l zV.1,Formula.satisfies_subset_iff,fp_filter_project_sat_l zV.1,
      Definitional.Term.eval_weaken]; rfl
  have proj (C H Q : P₀.Domain) : Fp_filter_project_d C k H Q ↔ Fp_filter_project_d (v C) (e T) (v H) (v Q) := by
    let ρ : Env P₀ 4 := ⟨fun i => [C,k,H,Q].get i,fun _ => C⟩
    exact (fp_filter_project_sat_l zV.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
      ((delta0_image_l v vi vf (fp_filter_project_delta_l ..) ρ).trans (fp_filter_project_sat_l z.1 _ _ _ _ _))
  obtain_dep ⟨O',rel,oo⟩ := ZF.exists_setRelationOn_of_denote zV I₀ ψ τ S'
  have law (p q : P₀.Domain) : Rd_entry_d p q O' ↔ Entry_d E (v p) (v q) O := by
    change P₀.PairMember I₀ p q O' ↔ _
    rw [oo,test,poset.edges]
    have hp : P₀.mem p S' ↔ E.mem (v p) S := sEq ▸ Iff.rfl
    have hq : P₀.mem q S' ↔ E.mem (v q) S := sEq ▸ Iff.rfl
    rw [← hp,← hq]
    apply and_congr_right
    intro hp₀
    apply and_congr_right
    intro hq₀
    constructor
    · rintro ⟨m,K,n,H,pm,qn,sub,u,hu,x,C,t,un,xc,pro⟩
      obtain_dep ⟨n',C',R',b,D',x',t',_,stage,_,un',xc',_⟩ := (old (v u)).mp hu
      obtain_dep ⟨en,ex⟩ := kpair_injective_l E (ep.mp un) un'
      obtain_dep ⟨ec,_⟩ := kpair_injective_l E (ex ▸ ep.mp xc) xc'
      have pS : E.mem (v p) S := hp.mp hp₀
      obtain_dep ⟨m',_,_,_,_,K',_,_,_,pm',_,_⟩ := (poset.conditions _).mp pS
      obtain_dep ⟨em,ek⟩ := kpair_injective_l E (ep.mp pm) pm'
      refine_pack ⟨m',n',C',R',b,v K,v H,em ▸ ep.mp pm,en ▸ ep.mp qn,?_,stage,ec ▸ (proj C K H).mp pro⟩
      intro a ha
      have hn : E.mem (e a) (v n) := en.symm ▸ eM.mpr ha
      let a₀ : P₀.Domain := ⟨e a,tr _ n.property (e a) hn⟩
      have hm : E.mem (e a) (v m) := sub a₀ hn
      exact eM.mp (em ▸ hm)
    · rintro ⟨m,n,C,R,b,K,H,pm,qn,sub,stage,pro⟩
      obtain_dep ⟨mV,kV⟩ := pm.mem_l E tr p.property
      obtain_dep ⟨nV,hV⟩ := qn.mem_l E tr q.property
      have qS : E.mem (v q) S := hq.mp hq₀
      obtain_dep ⟨n',C',R',b',D,H',hn,stage',pow,qn',_,_⟩ := (poset.conditions _).mp qS
      obtain_dep ⟨eq,_⟩ := kpair_injective_l E qn' qn
      have eq₀ := ei eq
      subst n'
      obtain_dep ⟨eqC,eqR,eqb⟩ := stage'.unique_l Z stage
      subst C' R' b'
      obtain_dep ⟨t,td⟩ := (kp_pair_l (ZF.modelsKP z)).total (e R) (e D)
      obtain_dep ⟨x,xc⟩ := (kp_pair_l (ZF.modelsKP z)).total (e C) t
      obtain_dep ⟨u,un⟩ := (kp_pair_l (ZF.modelsKP z)).total (e n) x
      have uj := (old u).mpr ⟨n,C,R,b,D,x,t,hn,stage,pow,un,xc,td⟩
      obtain_dep ⟨_,xV,cV,tV,_,_⟩ := data uj un xc td
      let C₁ : P₀.Domain := ⟨e C,cV⟩
      let K₁ : P₀.Domain := ⟨K,kV⟩
      let H₁ : P₀.Domain := ⟨H,hV⟩
      refine_pack ⟨⟨e m,mV⟩,K₁,⟨e n,nV⟩,H₁,ep.mpr pm,ep.mpr qn,?_,⟨u,tr _ j.property u uj⟩,uj,
        ⟨x,xV⟩,C₁,⟨t,tV⟩,ep.mpr un,ep.mpr xc,(proj C₁ K₁ H₁).mpr pro⟩
      intro a ha
      change E.mem (v a) (e m)
      obtain_dep ⟨a',ha',eq⟩ := (ef n (v a)).mp ha
      exact eq ▸ eM.mpr (sub a' ha')
  refine ⟨sV,?_⟩
  have same : v O' = O := z.1.eq_of_same_members _ _ fun a => by
    constructor
    · intro ha
      obtain ⟨r,hr,rfl⟩ := (vf O' a).mp ha
      obtain_dep ⟨p,q,pq⟩ := rel.1 r hr
      obtain_dep ⟨b,bp,hb⟩ := (law p q).mp ⟨r,pq,hr⟩
      exact kpair_unique_l E z.1 bp (ep.mp pq) ▸ hb
    · intro ha
      -- O 是一张以实际条件为端点的关系图。
      obtain_dep ⟨p,q,pair⟩ := poset.relation a ha
      have pq : Entry_d E p q O := ⟨a,pair,ha⟩
      obtain_dep ⟨pS,qS,_⟩ := (poset.edges p q).mp pq
      let p₀ : P₀.Domain := ⟨p,tr S sV p pS⟩
      let q₀ : P₀.Domain := ⟨q,tr S sV q qS⟩
      obtain_dep ⟨r,rp,hr⟩ := (law p₀ q₀).mpr pq
      exact kpair_unique_l E z.1 (ep.mp rp) pair ▸ (show E.mem (v r) (v O') from hr)
  exact same ▸ O'.property

/-- 加强由真实滤子的前缀投影计算。用原全乘积顺序定义投影，因而可跨不同长度。 -/
theorem cc_order_l (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
    (z : E.Models ZF) (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {H : E.Domain} (readH : ∀ x, E.mem x H ↔ ∃ p, G p ∧ e p = x)
    {B T : M.Domain} (product : Fp_product_d Z ω η B T) :
    ∃ S V, Cc_poset_d hZFC e G ω η B T S V := by
  obtain_dep ⟨J,S,chart,memS⟩ := cc_carrier_l hZFC h z e inj full readH product
  let σ : Env E 2 := ⟨fun i => [J,e T].get i,fun _ => J⟩
  let φ : BinarySchema 2 := { code := closedₛ cc_order_m (.bound 2) (.bound 3) (.bound 1) .newest }
  have sat p q : φ.denote σ p q ↔ ∃ m K n H, KPair_d E p m K ∧ KPair_d E q n H ∧ E.MemberSubset n m ∧
      ∃ v, E.mem v J ∧ ∃ y C t, KPair_d E v n y ∧ KPair_d E y C t ∧ Fp_filter_project_d C (e T) K H := by
    simp only [φ,cc_order_m,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff,kpair0_sat_l z.1,Formula.satisfies_subset_iff,fp_filter_project_sat_l z.1,
      Definitional.Term.eval_weaken]
    rfl
  obtain_dep ⟨V,rel,edges⟩ := ZF.exists_setRelationOn_of_denote z (kp_pair_l (ZF.modelsKP z)) φ σ S
  have subImage {n m : M.Domain} : E.MemberSubset (e n) (e m) ↔ M.MemberSubset n m := by
    constructor
    · intro sub x hx
      exact (image_member_l e inj full).mp (sub (e x) ((image_member_l e inj full).mpr hx))
    · intro sub x hx
      obtain ⟨d,hd,rfl⟩ := (full n x).mp hx
      exact (image_member_l e inj full).mpr (sub d hd)
  have order p q : Entry_d E p q V ↔ E.mem p S ∧ E.mem q S ∧
      ∃ (m n C S₀ b : M.Domain) (K H : E.Domain),
        KPair_d E p (e m) K ∧ KPair_d E q (e n) H ∧ M.MemberSubset n m ∧
        Fp_stage_d Z ω η n C S₀ b ∧ Fp_filter_project_d (e C) (e T) K H := by
    refine (edges p q).trans (and_congr_right fun hp => and_congr_right fun hq => (sat p q).trans ⟨?_,?_⟩)
    · rintro ⟨m,K,n,H,pp,pq,sub,v,hv,y,C,t,p₂,p₁,project⟩
      obtain_dep ⟨m₀,_,_,_,_,K₀,_,_,_,r,_,_⟩ := (memS p).mp hp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l E pp r
      obtain_dep ⟨n₀,C₀,S₀,b,D,y₀,t₀,_,stage,_,q₂,q₁,_⟩ := (chart v).mp hv
      obtain ⟨rfl,rfl⟩ := kpair_injective_l E p₂ q₂
      obtain ⟨rfl,rfl⟩ := kpair_injective_l E p₁ q₁
      exact_pack ⟨m₀,n₀,C₀,S₀,b,_,H,pp,pq,subImage.mp sub,stage,project⟩
    · rintro ⟨m,n,C,S₀,b,K,H,pp,pq,sub,stage,project⟩
      obtain_dep ⟨n₀,C₀,S₁,b₀,D,H₀,hn,stage₀,pow,pq₀,_,_⟩ := (memS q).mp hq
      obtain_dep ⟨eq,_⟩ := kpair_injective_l E pq pq₀
      obtain rfl := inj eq
      obtain ⟨rfl,rfl,rfl⟩ := stage.unique_l Z stage₀
      let Iₑ := kp_pair_l (ZF.modelsKP z)
      obtain ⟨t,p₀⟩ := Iₑ.total (e S₀) (e D)
      obtain ⟨y,p₁⟩ := Iₑ.total (e C) t
      obtain ⟨v,p₂⟩ := Iₑ.total (e n) y
      exact_pack ⟨e m,K,e n,H,pp,pq,subImage.mpr sub,v,(chart v).mpr ⟨n,C,S₀,b,D,y,t,hn,stage,pow,p₂,p₁,p₀⟩,
        y,e C,t,p₂,p₁,project⟩
  have readT := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) z.1
  have inProduct {n C S₀ b : M.Domain} (hn : M.mem n ω) (stage : Fp_stage_d Z ω η n C S₀ b)
      {x : M.Domain} (hx : M.mem x C) : M.mem x B :=
    ((stage.stage.product_read_l Z product hn).1 x |>.mp hx).1
  have memE {x D : M.Domain} : E.mem (e x) (e D) ↔ M.mem x D := image_member_l e inj full
  refine ⟨S,V,⟨memS,⟨?_,?_,?_⟩,order,rel.1⟩⟩
  · intro p hp
    obtain_dep ⟨n,C,S₀,b,_,H,hn,stage,_,pair,g,_⟩ := (memS p).mp hp
    refine (order p p).mpr ⟨hp,hp,n,n,C,S₀,b,H,H,pair,pair,fun _ h => h,stage,fun q => ⟨?_,?_⟩⟩
    · intro hq
      have qc := (g.proper q hq).1
      obtain ⟨x,hx,rfl⟩ := (full C q).mp qc
      have xt := inProduct hn stage hx
      exact ⟨qc,e x,hq,(readT x x T).mp ((product.order x x).mpr ⟨xt,xt,Fp_le_d.refl_l (I) x⟩)⟩
    · rintro ⟨hq,r,hr,rq⟩
      obtain ⟨x,hx,rfl⟩ := (full C q).mp hq
      obtain ⟨y,hy,rfl⟩ := (full C r).mp (g.proper r hr).1
      exact g.upward _ _ hr hq ((readT y x S₀).mp
        (((stage.stage.product_read_l Z product hn).2 y x).mpr ⟨hy,hx,(readT y x T).mpr rq⟩))
  · intro p q r hp hq hr pq qr
    obtain_dep ⟨_,_,i,j,D,R₀,b,K,H,pp,pq₀,sub,mid,kh⟩ := (order p q).mp pq
    obtain_dep ⟨_,_,j',k,C,S₀,d,H',F,pq₁,pr,sub',last,hf⟩ := (order q r).mp qr
    obtain ⟨eq,rfl⟩ := kpair_injective_l E pq₀ pq₁
    obtain rfl := inj eq
    obtain_dep ⟨i₀,B₀,R₁,b₀,_,K₀,hi,first,_,pp₀,gK,_⟩ := (memS p).mp hp
    obtain ⟨ei,rfl⟩ := kpair_injective_l E pp pp₀
    obtain rfl := inj ei
    obtain_dep ⟨j₀,D₀,R₂,b₁,_,H₀,hj,mid₀,_,pq₂,gH,_⟩ := (memS q).mp hq
    obtain ⟨ej,rfl⟩ := kpair_injective_l E pq₀ pq₂
    obtain rfl := inj ej
    obtain ⟨rfl,rfl,rfl⟩ := mid.unique_l Z mid₀
    refine (order p r).mpr ⟨hp,hr,i,k,C,S₀,d,K,F,pp,pr,fun x hx => sub x (sub' x hx),last,
      fun x => ⟨?_,?_⟩⟩
    · intro hx
      obtain_dep ⟨xc,y,yH,yx⟩ := (hf x).mp hx
      obtain_dep ⟨_,t,tK,ty⟩ := (kh y).mp yH
      obtain ⟨x₀,xc₀,rfl⟩ := (full C x).mp xc
      obtain ⟨y₀,yd,rfl⟩ := (full D y).mp (gH.proper y yH).1
      obtain ⟨t₀,ht,rfl⟩ := (full B₀ t).mp (gK.proper t tK).1
      have O := product.order_l Z
      have yx₀ := (readT y₀ x₀ T).mpr yx
      exact ⟨xc,e t₀,tK,(readT t₀ x₀ T).mp (O.trans t₀ y₀ x₀ (inProduct hi first ht) (inProduct hj mid yd)
        ((product.order y₀ x₀).mp yx₀).2.1 ((readT t₀ y₀ T).mpr ty) yx₀)⟩
    · rintro ⟨xc,t,tK,tx⟩
      obtain ⟨x₀,hx,rfl⟩ := (full C x).mp xc
      obtain ⟨t₀,ht,rfl⟩ := (full B₀ t).mp (gK.proper t tK).1
      have le := ((product.order t₀ x₀).mp ((readT t₀ x₀ T).mpr tx)).2.2
      obtain_dep ⟨y,cut,fy⟩ := ((first.stage.conditions t₀).mp ht).restrict_l Z sub
      have hy := (mid.stage.conditions y).mpr fy
      have ty : Fp_le_d (I) t₀ y := fun a s as => ⟨s,((cut.2 a s).mp as).2,fun _ h => h⟩
      have yx : Fp_le_d (I) y x₀ := by
        intro a s as
        obtain_dep ⟨u,au,su⟩ := le a s as
        exact ⟨u,(cut.2 a u).mpr ⟨sub' a ((((last.stage.conditions x₀).mp hx).domain a).mpr ⟨s,as⟩),au⟩,su⟩
      have yt := inProduct hj mid hy
      have hY := (kh (e y)).mpr ⟨memE.mpr hy,e t₀,tK,(readT t₀ y T).mp
        ((product.order t₀ y).mpr ⟨inProduct hi first ht,yt,ty⟩)⟩
      exact (hf (e x₀)).mpr ⟨xc,e y,hY,(readT y x₀ T).mp
        ((product.order y x₀).mpr ⟨yt,((product.order t₀ x₀).mp ((readT t₀ x₀ T).mpr tx)).2.1,yx⟩)⟩
  · intro p _ le
    exact False.elim (KP.mem_irrefl_d (ZF.modelsKP z) S ((order p S).mp le).2.1)

/-- 零长度滤子来自地面，因此实际偏序已有最大条件。 -/
theorem cc_top_l (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
    (z : E.Models ZF) (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {B T : M.Domain} (product : Fp_product_d Z ω η B T) {S V : E.Domain}
    (poset : Cc_poset_d hZFC e G ω η B T S V) :
    ∃ q, E.mem q S ∧ ∀ p, E.mem p S → Entry_d E p q V := by
  obtain_dep ⟨o,empty,ho⟩ := h.omega.1.1
  obtain_dep ⟨C,R₀,b,stage⟩ := product.stage_l Z h.omega ho h.heights
  obtain_dep ⟨D,pow⟩ := ZF.exists_powerSet Z C
  have noEntries {x d : M.Domain} (hx : M.mem x C) (hd : M.mem d x) : False := by
    have fx := (stage.stage.conditions x).mp hx
    obtain_dep ⟨i,s,is⟩ := fx.function.1 d hd
    exact empty i ((fx.domain i).mpr ⟨s,d,is,hd⟩)
  have only x (hx : M.mem x C) : x = b :=
    Z.1.eq_of_same_members x b (fun d => ⟨fun hd => (noEntries hx hd).elim,
      fun hd => (noEntries stage.member hd).elim⟩)
  have gen : Generic_d M C R₀ C (fun p => M.mem p C) := by
    refine ⟨fun p hp => ⟨hp,fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) C (eq ▸ hp)⟩,
      ⟨b,stage.member⟩,fun _ _ _ hq _ => hq,?_,?_⟩
    · intro p q hp hq
      exact ⟨b,stage.member,only p hp ▸ stage.top b stage.member,only q hq ▸ stage.top b stage.member⟩
    · intro p hp X dense
      have ppos := fun eq : p = C => KP.mem_irrefl_d (ZF.modelsKP Z) C (eq ▸ hp)
      obtain_dep ⟨r,hr,rX⟩ := dense p ⟨hp,ppos,(stage.stage.order_l Z).refl p hp⟩
      exact ⟨r,hr.1,rX⟩
  have gset := image_gset_l Z z.1 e inj full gen (𝒟 := D) (H := e C) (full C)
  have subC : M.MemberSubset C B := fun p hp => (((stage.stage.product_read_l Z product ho).1 p).mp hp).1
  obtain_dep ⟨s,_⟩ := h.stage_l hZFC o ho
  let g := h.low_generic_l hZFC s
  let O := ct_order_l Z s.carrier s.order
  obtain_dep ⟨c,hc⟩ := g.inhabited
  obtain_dep ⟨j,jc,jf,ji⟩ := check_map_l O Z g hc
  have low : Ct_subset_at_d Z e G s B (e C) := by
    refine_pack ⟨?_,j,j C,fun d => (gval_check_map_l O Z g hc j jc d (j d)).mpr rfl,?_,
      fun _ => (image_member_l e inj full).trans (image_member_l j ji jf).symm⟩
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := (full C x).mp hx
      exact (full B (e p)).mpr ⟨p,subC p hp,rfl⟩
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := (jf C x).mp hx
      exact (jf B (j p)).mpr ⟨p,subC p hp,rfl⟩
  obtain_dep ⟨q,pair⟩ := (kp_pair_l (ZF.modelsKP z)).total (e o) (e C)
  have hq := (poset.conditions q).mpr ⟨o,C,R₀,b,D,e C,ho,stage,pow,pair,gset,⟨s,low⟩⟩
  refine ⟨q,hq,fun p hp => ?_⟩
  obtain_dep ⟨n,C₀,S₀,b₀,D₀,H,hn,stage₀,_,ph,gH,_⟩ := (poset.conditions p).mp hp
  refine (poset.edges p q).mpr ⟨hp,hq,n,o,C,R₀,b,H,e C,ph,pair,fun x hx => (empty x hx).elim,stage,fun x => ⟨?_,And.left⟩⟩
  intro hx
  obtain ⟨x₀,hx₀,rfl⟩ := (full C x).mp hx
  obtain_dep ⟨y,hy⟩ := gH.inhabited
  obtain ⟨y₀,hy₀,rfl⟩ := (full C₀ y).mp (gH.proper y hy).1
  have yB := (((stage₀.stage.product_read_l Z product hn).1 y₀).mp hy₀).1
  have le : Fp_le_d (I) y₀ x₀ := fun i a ia => (empty i (((stage.stage.conditions x₀).mp hx₀).domain i
    |>.mpr ⟨a,ia⟩)).elim
  exact ⟨hx,e y₀,hy,(image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) z.1 y₀ x₀ T).mp
    ((product.order y₀ x₀).mpr ⟨yB,subC x₀ hx₀,le⟩)⟩

/-- 在真实上方塔强迫扩张中，原高度图同时给出全乘积和共同强迫本身。 -/
theorem cr_common_forcing_l (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
    (e : M.Domain → (extension_l M Z P R P G).Domain)
    (inj : Function.Injective e)
    (full : ∀ a y, (extension_l M Z P R P G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M P R P G a (e a))
    (lim : M.IsLimitOrdinal m) (wW : M.mem ω W) :
    let E := extension_l M Z P R P G
    ∃ B T S V, Fp_product_d Z ω η B T ∧ M.mem B W ∧ M.mem T W ∧ Cc_poset_d hZFC e G ω η B T S V ∧
      ∃ p, E.mem p S ∧ ∀ q, E.mem q S → Entry_d E q p V := by
  let O := ft_order_l Z h.carrier h.order
  have z := preserves_zf_l O Z h.generic
  obtain_dep ⟨H,readH,_⟩ := h.generic.value_set_l Z O e ground
  obtain_dep ⟨B,_,prod⟩ := fp_product_l Z h.omega h.heights
  have bW := prod.rank_mem_l Z h.omega h.rank lim wW (ZF.v_ordinal_mem_l I Z h.rank h.below)
    (fun i κ edge => (v_ordinal_l I h.boundRank).transitive.memberSubset (h.bound i κ edge))
  let σ : Env M 0 := ⟨Fin.elim0,fun _ => B⟩
  let φ : BinarySchema 0 := { code := closedₛ fp_le_m (𝒞 := kpair_convention_l) (.bound 1) .newest }
  obtain_dep ⟨T,rel,law⟩ := ZF.exists_setRelationOn_of_denote Z I φ σ B
  have product : Fp_product_d Z ω η B T := ⟨prod.conditions,fun p q => (law p q).trans
    (and_congr_right fun _ => and_congr_right fun _ => readₛ fp_le_sat_l I ..)⟩
  have tW := v_relation_mem_l I h.rank lim bW (fun d hd => by
    obtain_dep ⟨p,q,pq⟩ := rel.1 d hd
    obtain_dep ⟨hp,hq⟩ := rel.2 p q ⟨d,pq,hd⟩
    exact ⟨p,hp,q,hq,pq⟩)
  obtain_dep ⟨S,V,poset⟩ := cc_order_l hZFC h z e inj full readH product
  exact_pack ⟨B,T,S,V,product,bW,tW,poset,cc_top_l hZFC h z e inj full product poset⟩

private set_predicate Cc_union_d / cc_union_m (L T x) in M :=
  ⟪∃ p ∈ L, ∃ n H, kpair0_sat_l(p, n, H) ∧ (∃ r ∈ H, rd_entry0_sat_l(r, x, T))⟫

/-- 在 T 内用同一个 L 读取实际的全乘积并，得到原 H 本身。 -/
theorem Cc_poset_d.union_in_model_l (z : E.Models ZF) {e : M.Domain → E.Domain}
    (ei : Function.Injective e) (ef : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {B T : M.Domain} {S V : E.Domain} (poset : Cc_poset_d hZFC e G ω η B T S V)
    {g : E.Domain → Prop} (gen : Generic_d E S V S g)
    (j : E.Domain → (extension_l E z S V S g).Domain) (ji : Function.Injective j)
    (jf : ∀ a x, (extension_l E z S V S g).mem x (j a) ↔ ∃ b, E.mem b a ∧ j b = x) :
    let F := extension_l E z S V S g
    ∀ {X L H : F.Domain}, F.TransitiveSet X → F.mem L X → F.mem (j (e B)) X → F.mem (j (e T)) X →
      (∀ x, F.mem x L ↔ ∃ p, g p ∧ j p = x) → F.MemberSubset H (j (e B)) →
      (∀ a : M.Domain, F.mem (j (e a)) H ↔ ∃ (p h : E.Domain) (n r : M.Domain),
        g p ∧ KPair_d E p (e n) h ∧ E.mem (e r) h ∧ Entry_d M r a T) →
      ∀ {nx : Nonempty {a // F.mem a X}}, (rt_model_l X nx).Models ZF → F.mem H X := by
  let F := extension_l E z S V S g
  let zF := preserves_zf_l poset.order z gen
  dsimp only
  intro X L H tr lX bX tX readL sub readH nx zX
  let N := rt_model_l (M := F) X nx
  let v : N.Domain → F.Domain := Subtype.val
  have vi : Function.Injective v := fun _ _ eq => Subtype.ext eq
  have vf (a : N.Domain) x : F.mem x (v a) ↔ ∃ b, N.mem b a ∧ v b = x :=
    ⟨fun hx => ⟨⟨x,tr a.val a.property x hx⟩,hx,rfl⟩,fun ⟨b,hb,eq⟩ => eq ▸ hb⟩
  let L₀ : N.Domain := ⟨L,lX⟩
  let B₀ : N.Domain := ⟨j (e B),bX⟩
  let T₀ : N.Domain := ⟨j (e T),tX⟩
  let φ : UnarySchema 2 := { code := closedₛ cc_union_m (.bound 1) (.bound 2) .newest }
  let σ : Env N 2 := ⟨fun i => [L₀,T₀].get i,fun _ => L₀⟩
  have sat x : φ.denote σ x ↔ ∃ p, N.mem p L₀ ∧ ∃ n h,
      KPair_d N p n h ∧ ∃ r, N.mem r h ∧ Entry_d N r x T₀ := by
    simp only [φ,cc_union_m,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff,kpair0_sat_l zX.1,rd_entry0_sat_l zX.1,Definitional.Term.eval_weaken]
    rfl
  obtain_dep ⟨Y,sep⟩ := ZF.separation_exists_d zX φ σ B₀
  have ev := image_entry_iff_l v vi vf (KP.exists_pair (ZF.modelsKP zX)) zF.1
  have ee := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) z.1
  have je := image_entry_iff_l j ji jf (KP.exists_pair (ZF.modelsKP z)) zF.1
  have em {a b : E.Domain} := image_member_l j ji jf (a := a) (b := b)
  have eq : v Y = H := zF.1.eq_of_same_members _ _ fun x => by
    constructor
    · intro hx
      let x₀ : N.Domain := ⟨x,tr _ Y.property x hx⟩
      obtain ⟨xB,xφ⟩ := (sep x₀).mp hx
      obtain_dep ⟨p,hp,n,h,pair,r,hr,rx⟩ := (sat x₀).mp xφ
      obtain_dep ⟨a,ha,ex⟩ := (jf (e B) x).mp xB
      obtain_dep ⟨b,_,ab⟩ := (ef B a).mp ha
      have bx : j (e b) = x := (congrArg j ab).trans ex
      obtain_dep ⟨q,gq,pq⟩ := (readL _).mp hp
      obtain_dep ⟨n',C,_,_,_,h',_,_,_,qp,gh,_⟩ := (poset.conditions q).mp (gen.proper q gq).1
      have pair' : KPair_d F p.val (v n) (v h) := image_kpair_l v vf pair
      rw [← pq] at pair'
      obtain_dep ⟨_,eh⟩ := kpair_injective_l F pair' (image_kpair_l j jf qp)
      obtain_dep ⟨r₀,hr₀,er⟩ := (jf h' (v r)).mp (eh ▸ hr)
      obtain_dep ⟨s,_,sr⟩ := (ef C r₀).mp (gh.proper r₀ hr₀).1
      have sb : Entry_d M s b T := (ee _ _ _).mpr ((je _ _ _).mpr
        ((congrArg j sr).symm ▸ er.symm ▸ bx.symm ▸ (ev _ _ _).mp rx))
      exact bx ▸ (readH b).mpr ⟨q,h',n',s,gq,qp,sr.symm ▸ hr₀,sb⟩
    · intro hx
      have xB := sub x hx
      obtain_dep ⟨a,ha,ex⟩ := (jf (e B) x).mp xB
      obtain_dep ⟨b,_,ab⟩ := (ef B a).mp ha
      have bx : j (e b) = x := (congrArg j ab).trans ex
      obtain_dep ⟨p,h,n,r,hp,pair,hr,ra⟩ := (readH b).mp (bx.symm ▸ hx)
      have pL := (readL _).mpr ⟨p,hp,rfl⟩
      have pp : KPair_d F (j p) (j (e n)) (j h) := image_kpair_l j jf pair
      have pX := tr L lX (j p) pL
      obtain_dep ⟨nX,hX⟩ := pp.mem_l F tr pX
      have rh := em.mpr hr
      let p₀ : N.Domain := ⟨j p,pX⟩
      let n₀ : N.Domain := ⟨j (e n),nX⟩
      let h₀ : N.Domain := ⟨j h,hX⟩
      let r₀ : N.Domain := ⟨j (e r),tr _ hX _ rh⟩
      let x₀ : N.Domain := ⟨x,tr _ bX x xB⟩
      have pp₀ : KPair_d N p₀ n₀ h₀ := (image_kpair_iff_l (ZF.modelsKP zX) zF.1 v vi vf).mpr pp
      have ra' : Entry_d F (j (e r)) x (j (e T)) := bx ▸ (je _ _ _).mp ((ee _ _ _).mp ra)
      exact (sep x₀).mpr ⟨xB,(sat x₀).mpr ⟨p₀,pL,n₀,h₀,pp₀,r₀,rh,
        (ev r₀ x₀ T₀).mpr ra'⟩⟩
  exact eq ▸ (show F.mem (v Y) X from Y.property)

/-- 外层泛型给出一个实际的全乘积条件集；在每个已接受的长度上精确恢复原滤子。 -/
theorem Cc_poset_d.union_l (z : E.Models ZF) {e : M.Domain → E.Domain}
    (inj : Function.Injective e) (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {B T : M.Domain} (product : Fp_product_d Z ω η B T) {S V : E.Domain}
    (poset : Cc_poset_d hZFC e G ω η B T S V) {g : E.Domain → Prop}
    (gen : Generic_d E S V S g) :
    let F := extension_l E z S V S g
    ∃ j : E.Domain → F.Domain, Function.Injective j ∧
      (∀ a x, F.mem x (j a) ↔ ∃ y, E.mem y a ∧ j y = x) ∧
      (∀ a, Gval_d E S V S g a (j a)) ∧
      ∃ H, F.MemberSubset H (j (e B)) ∧
        (∀ a : M.Domain, F.mem (j (e a)) H ↔ ∃ (p h : E.Domain) (n r : M.Domain),
          g p ∧ KPair_d E p (e n) h ∧ E.mem (e r) h ∧ Entry_d M r a T) ∧
        ∀ (p h : E.Domain) (n C R₀ b : M.Domain), g p → KPair_d E p (e n) h →
          Fp_stage_d Z ω η n C R₀ b → ∀ x, F.mem x (j (e C)) → (F.mem x H ↔ F.mem x (j h)) := by
  let F := extension_l E z S V S g
  obtain_dep ⟨s,hs⟩ := gen.inhabited
  obtain_dep ⟨j,jc,jf,ji⟩ := check_map_l poset.order z gen hs
  have ground a := (gval_check_map_l poset.order z gen hs j jc a (j a)).mpr rfl
  obtain_dep ⟨L,lmem,_⟩ := gen.value_set_l z poset.order j ground
  have zF := preserves_zf_l poset.order z gen
  let σ : Env F 2 := ⟨fun i => [L,j (e T)].get i,fun _ => L⟩
  let φ : UnarySchema 2 := { code := closedₛ cc_union_m (.bound 1) (.bound 2) .newest }
  have sat x : φ.denote σ x ↔ ∃ p, F.mem p L ∧ ∃ n h,
      KPair_d F p n h ∧ ∃ r, F.mem r h ∧ Entry_d F r x (j (e T)) := by
    simp only [φ,cc_union_m,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff,kpair0_sat_l zF.1,rd_entry0_sat_l zF.1,Definitional.Term.eval_weaken]
    rfl
  obtain_dep ⟨H,sep⟩ := ZF.separation_exists_d zF φ σ (j (e B))
  have je := image_entry_iff_l j ji jf (KP.exists_pair (ZF.modelsKP z)) zF.1
  have ee := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) z.1
  have read a : F.mem (j (e a)) H ↔ ∃ (p h : E.Domain) (n r : M.Domain),
      g p ∧ KPair_d E p (e n) h ∧ E.mem (e r) h ∧ Entry_d M r a T := by
    constructor
    · intro ha
      obtain_dep ⟨p,hp,n,h,ph,r,hr,ra⟩ := (sat _).mp ((sep _).mp ha).2
      obtain ⟨p₀,hp₀,rfl⟩ := (lmem p).mp hp
      obtain_dep ⟨n₀,C,R₀,b,D,h₀,_,stage,_,pair,gen₀,_⟩ :=
        (poset.conditions p₀).mp (gen.proper p₀ hp₀).1
      obtain ⟨rfl,rfl⟩ := kpair_injective_l F ph (image_kpair_l j jf pair)
      obtain ⟨r₀,hr₀,rfl⟩ := (jf h₀ r).mp hr
      obtain ⟨r',_,rfl⟩ := (full C r₀).mp (gen₀.proper r₀ hr₀).1
      exact_pack ⟨p₀,h₀,n₀,r',hp₀,pair,hr₀,(ee r' a T).mpr ((je (e r') (e a) (e T)).mpr ra)⟩
    · rintro ⟨p,h,n,r,hp,pair,hr,ra⟩
      have aB := ((product.order r a).mp ra).2.1
      exact (sep _).mpr ⟨(image_member_l j ji jf).mpr ((image_member_l e inj full).mpr aB),
        (sat _).mpr ⟨j p,(lmem _).mpr ⟨p,hp,rfl⟩,j (e n),j h,image_kpair_l j jf pair,
          j (e r),(image_member_l j ji jf).mpr hr,(je (e r) (e a) (e T)).mp ((ee r a T).mp ra)⟩⟩
  refine_pack ⟨j,ji,jf,ground,H,fun x hx => ((sep x).mp hx).1,read,?_⟩
  intro p h n C R₀ b hp php stage x hx
  obtain ⟨y,hy,rfl⟩ := (jf (e C) x).mp hx
  obtain ⟨a,ha,rfl⟩ := (full C y).mp hy
  apply (read a).trans
  apply Iff.trans _ (image_member_l j ji jf).symm
  have pS := (gen.proper p hp).1
  obtain_dep ⟨n₀,_,_,_,_,h₀,hn,_,_,pp,_,_⟩ := (poset.conditions p).mp pS
  have hn' : M.mem n ω := (inj (kpair_injective_l E php pp).1).symm ▸ hn
  have aB := (((stage.stage.product_read_l Z product hn').1 a).mp ha).1
  constructor
  · rintro ⟨q,K,m,r,hq,pq,hr,ra⟩
    obtain_dep ⟨t,ht,tp,tq⟩ := gen.directed p q hp hq
    obtain_dep ⟨_,_,i,n',C',R',b',J,h',pt,pp',_,stage',project⟩ := (poset.edges t p).mp tp
    obtain ⟨eq,rfl⟩ := kpair_injective_l E pp' php
    obtain rfl := inj eq
    obtain ⟨rfl,rfl,rfl⟩ := stage'.unique_l Z stage
    obtain_dep ⟨_,_,i',m',D,R₁,c,J',K',pt',pq',_,_,pr⟩ := (poset.edges t q).mp tq
    obtain ⟨_,rfl⟩ := kpair_injective_l E pq' pq
    obtain ⟨_,rfl⟩ := kpair_injective_l E pt' pt
    obtain_dep ⟨_,v,hv,vr⟩ := (pr (e r)).mp hr
    obtain_dep ⟨i₀,C₀,R₂,b₀,D₀,H₀,hi,stage₀,_,pt₀,g₀,_⟩ :=
      (poset.conditions t).mp (gen.proper t ht).1
    obtain ⟨_,rfl⟩ := kpair_injective_l E pt pt₀
    obtain ⟨v₀,vc,rfl⟩ := (full C₀ v).mp (g₀.proper v hv).1
    have vB := (((stage₀.stage.product_read_l Z product hi).1 v₀).mp vc).1
    have vr₀ := (ee v₀ r T).mpr vr
    have va := (product.order_l Z).trans v₀ r a vB ((product.order r a).mp ra).1 aB vr₀ ra
    exact (project (e a)).mpr ⟨(image_member_l e inj full).mpr ha,e v₀,hv,(ee v₀ a T).mp va⟩
  · intro hx
    exact_pack ⟨p,h,n,a,hp,php,hx,(product.order_l Z).refl a aB⟩

/-- 两个原乘积条件的见证可一起送进同一个已接受前缀，随后在该实际滤子内取共同加强。 -/
theorem Cc_poset_d.union_filter_l (z : E.Models ZF) {e : M.Domain → E.Domain}
    (inj : Function.Injective e) (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {B T : M.Domain} (product : Fp_product_d Z ω η B T) {S V : E.Domain}
    (poset : Cc_poset_d hZFC e G ω η B T S V) {g : E.Domain → Prop}
    (gen : Generic_d E S V S g) :
    let F := extension_l E z S V S g
    ∃ j : E.Domain → F.Domain, Function.Injective j ∧
      (∀ a x, F.mem x (j a) ↔ ∃ y, E.mem y a ∧ j y = x) ∧
      (∀ a, Gval_d E S V S g a (j a)) ∧
      ∃ H, F.MemberSubset H (j (e B)) ∧
        (∀ a : M.Domain, F.mem (j (e a)) H ↔ ∃ (p h : E.Domain) (n r : M.Domain),
          g p ∧ KPair_d E p (e n) h ∧ E.mem (e r) h ∧ Entry_d M r a T) ∧
        (∀ D, Gset_d (j (e B)) (j (e T)) (j (e B)) D H ↔
          ∀ p, F.mem p H → ∀ D₀, F.mem D₀ D →
            Dense_d F (j (e B)) (j (e T)) (j (e B)) (fun q => F.mem q D₀) p →
            ∃ p, F.mem p H ∧ F.mem p D₀) ∧
        ∀ (p h : E.Domain) (n C R₀ b : M.Domain), g p → KPair_d E p (e n) h →
          Fp_stage_d Z ω η n C R₀ b → ∀ x, F.mem x (j (e C)) → (F.mem x H ↔ F.mem x (j h)) := by
  let F := extension_l E z S V S g
  have zF := preserves_zf_l poset.order z gen
  obtain_dep ⟨j,ji,jf,ground,H,sub,read,restrict⟩ := poset.union_l hZFC z inj full product gen
  let k := j ∘ e
  have ki : Function.Injective k := ji.comp inj
  have kf (A : M.Domain) (x : F.Domain) : F.mem x (k A) ↔ ∃ a, M.mem a A ∧ k a = x := by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := (jf (e A) x).mp hx
      obtain ⟨a,ha,rfl⟩ := (full A y).mp hy
      exact ⟨a,ha,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact (jf (e A) (k a)).mpr ⟨e a,(full A (e a)).mpr ⟨a,ha,rfl⟩,rfl⟩
  have ee := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) z.1
  have ke := image_entry_iff_l k ki kf (KP.exists_pair (ZF.modelsKP Z)) zF.1
  have proper p (hp : F.mem p H) : F.mem p (k B) ∧ p ≠ k B := by
    refine ⟨sub p hp,?_⟩
    intro eq
    subst p
    exact KP.mem_irrefl_d (ZF.modelsKP Z) B ((image_member_l k ki kf).mp (sub _ hp))
  refine_pack ⟨j,ji,jf,ground,H,sub,read,fun D => ⟨fun H => H.meets,?_⟩,restrict⟩
  intro meets
  refine ⟨proper,?_,?_,?_,meets⟩
  · obtain_dep ⟨p,hp⟩ := gen.inhabited
    obtain_dep ⟨n,C,R₀,b,D₀,h,hn,stage,_,pair,hg,_⟩ := (poset.conditions p).mp (gen.proper p hp).1
    obtain_dep ⟨r,hr⟩ := hg.inhabited
    obtain ⟨r₀,hr₀,rfl⟩ := (full C r).mp (hg.proper _ hr).1
    refine ⟨k r₀,(read r₀).mpr ⟨p,h,n,r₀,hp,pair,hr,(product.order_l Z).refl _ ?_⟩⟩
    exact (((stage.stage.product_read_l Z product hn).1 r₀).mp hr₀).1
  · intro x y hx hy xy
    obtain ⟨a,_,rfl⟩ := (kf B x).mp (sub x hx)
    obtain ⟨b,hb,rfl⟩ := (kf B y).mp hy
    obtain_dep ⟨p,h,n,r,hp,pair,hr,ra⟩ := (read a).mp hx
    have rb := (product.order_l Z).trans r a b ((product.order r a).mp ra).1
      ((product.order r a).mp ra).2.1 hb ra ((ke a b T).mpr xy)
    exact (read b).mpr ⟨p,h,n,r,hp,pair,hr,rb⟩
  · intro x y hx hy
    obtain ⟨a,aB,rfl⟩ := (kf B x).mp (sub x hx)
    obtain ⟨b,bB,rfl⟩ := (kf B y).mp (sub y hy)
    obtain_dep ⟨p,h,n,r,hp,ph,hr,ra⟩ := (read a).mp hx
    obtain_dep ⟨q,h',n',s,hq,qh,hs,sb⟩ := (read b).mp hy
    obtain_dep ⟨t,ht,tp,tq⟩ := gen.directed p q hp hq
    obtain_dep ⟨m,C,R₀,o,D₀,K,hm,stage,_,tk,gK,_⟩ := (poset.conditions t).mp (gen.proper t ht).1
    have lift {p h : E.Domain} {n r : M.Domain} (tp : Entry_d E t p V)
        (ph : KPair_d E p (e n) h) (hr : E.mem (e r) h) :
        ∃ v, E.mem v K ∧ Entry_d E v (e r) (e T) := by
      obtain_dep ⟨_,_,_,_,_,_,_,K',J,tk',ph',_,_,project⟩ := (poset.edges t p).mp tp
      obtain ⟨_,rfl⟩ := kpair_injective_l E tk' tk
      obtain ⟨_,rfl⟩ := kpair_injective_l E ph' ph
      exact ((project (e r)).mp hr).2
    obtain_dep ⟨v,hv,vr⟩ := lift tp ph hr
    obtain_dep ⟨w,hw,ws⟩ := lift tq qh hs
    obtain_dep ⟨u,hu,uv,uw⟩ := gK.directed v w hv hw
    have small {x} (hx : E.mem x K) : ∃ c, M.mem c B ∧ e c = x := by
      obtain ⟨c,hc,rfl⟩ := (full C x).mp (gK.proper x hx).1
      exact ⟨c,(((stage.stage.product_read_l Z product hm).1 c).mp hc).1,rfl⟩
    obtain ⟨c,cB,rfl⟩ := small hu
    obtain ⟨d,dB,rfl⟩ := small hv
    obtain ⟨l,lB,rfl⟩ := small hw
    have orders := (stage.stage.product_read_l Z product hm).2
    have cd := ((orders c d).mp ((ee c d R₀).mpr uv)).2.2
    have cl := ((orders c l).mp ((ee c l R₀).mpr uw)).2.2
    have rB := ((product.order r a).mp ra).1
    have sB := ((product.order s b).mp sb).1
    have O := product.order_l Z
    have cr := O.trans c d r cB dB rB cd ((ee d r T).mpr vr)
    have cs := O.trans c l s cB lB sB cl ((ee l s T).mpr ws)
    exact ⟨k c,(read c).mpr ⟨t,K,m,c,ht,tk,hu,O.refl c cB⟩,
      (ke c a T).mp (O.trans c r a cB rB aB cr ra),
      (ke c b T).mp (O.trans c s b cB sB bB cs sb)⟩

end YesMetaZFC.SetTheory.Stationary

