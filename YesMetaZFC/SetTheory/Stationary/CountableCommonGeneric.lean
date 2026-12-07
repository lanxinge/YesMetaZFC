import YesMetaZFC.SetTheory.Stationary.CountableCommonCollapse
import YesMetaZFC.SetTheory.Stationary.CountableOldOrdinals
import YesMetaZFC.Model.Forcing.Collapse.ProductPrefixExtension

/-! # 共同偏序的有限延长与原全乘积稠密性 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)

include h

theorem cc_heights_mono_l
    (inc : ∀ i j δ ε, M.SuccessorOf j i → Rd_entry_d i δ η → Rd_entry_d j ε η → M.mem δ ε) :
    ∀ i j δ ε, M.mem i j → Rd_entry_d i δ η → Rd_entry_d j ε η → M.mem δ ε := by
  let φ : BinarySchema 0 := { code := closedₛ .conj (.mem (.bound 1) .newest) (Formula.isOrdinal .newest) }
  let σ : Env M 0 := ⟨Fin.elim0,fun _ => ω⟩
  have sat x y : φ.denote σ x y ↔ M.mem x y ∧ M.IsOrdinal y := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,Formula.satisfies_isOrdinal_iff]
    rfl
  have all := ZF.rel_chain_l I Z φ σ h.omega h.heights (by
    intro x y z _ _ _ xy yz
    have hyz := (sat y z).mp yz
    exact (sat x z).mpr ⟨hyz.2.transitive y hyz.1 x ((sat x y).mp xy).1,hyz.2⟩) (by
      intro i j δ ε sj ie je
      obtain_dep ⟨_,_,_,_,reg,_,_,_⟩ := h.woodin j ε je
      exact (sat δ ε).mpr ⟨inc i j δ ε sj ie je,reg.1.1⟩)
  exact fun i j δ ε ij ie je => ((sat δ ε).mp (all i j δ ε ij ie je)).1

/-- 在同一个实际低塔中，保留旧前缀并加入给定更长条件。 -/
theorem cc_extend_l (z : E.Models ZF) {e : M.Domain → E.Domain}
    (ei : Function.Injective e) (ef : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {Ht : E.Domain} (hits : ∀ x, E.mem x Ht ↔ ∃ p, G p ∧ e p = x)
    (inc : ∀ i j δ ε, M.SuccessorOf j i → Rd_entry_d i δ η → Rd_entry_d j ε η → M.mem δ ε)
    {B T : M.Domain} (product : Fp_product_d Z ω η B T) {S V : E.Domain}
    (poset : Cc_poset_d hZFC e G ω η B T S V)
    {p H : E.Domain} {n l C R₀ b D C' R' b' d c : M.Domain}
    {s : Cr_stage_m Z ω η} (pS : E.mem p S) (pair : KPair_d E p (e n) H)
    (small : Fp_stage_d Z ω η n C R₀ b) (pow : M.IsPowerSetOf D C)
    (gen : Gset_d (e C) (e R₀) (e C) (e D) H)
    (low : Ct_subset_at_d Z e G s B H)
    (large : Fp_stage_d Z ω η l C' R' b') (nl : M.MemberSubset n l) (nw : M.mem n ω) (lw : M.mem l ω)
    (dp : M.mem d C') (cd : M.IsRestrictionOf I c d n) (hc : E.mem (e c) H) :
    ∃ q H', Entry_d E q p V ∧ KPair_d E q (e l) H' ∧ E.mem (e d) H' := by
  classical
  have sw := h.heights.input_mem_of_pairMember s.edge
  have oo := h.omega.isOrdinal (ZF.modelsKP Z)
  obtain_dep ⟨k,kw,lk,sk⟩ : ∃ k, M.mem k ω ∧ M.MemberSubset l k ∧ M.MemberSubset s.index k := by
    rcases oo.wellOrder.linear.compare l lw s.index sw with eq | lt | gt
    · exact ⟨s.index,sw,fun x hx => (eq x).mp hx,fun _ h => h⟩
    · exact ⟨s.index,sw,(oo.mem sw).transitive l lt,fun _ h => h⟩
    · exact ⟨l,lw,fun _ h => h,(oo.mem lw).transitive s.index gt⟩
  obtain_dep ⟨t₀,ks,tw⟩ := h.omega.1.2 k kw
  obtain_dep ⟨t,eq⟩ := h.stage_l hZFC t₀ tw
  obtain_dep ⟨κ,_,edge⟩ := h.heights.2.2 k kw
  have kt : M.mem k t.index := eq.symm ▸ ((ks k).mpr (Or.inr fun _ => Iff.rfl))
  have mo := cc_heights_mono_l hZFC h inc
  have st : M.mem s.height t.height := by
    have si : M.mem s.index t₀ := by
      apply (ks s.index).mpr
      rcases oo.wellOrder.linear.compare s.index sw k kw with eq | lt | gt
      · exact Or.inr eq
      · exact Or.inl lt
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) k (sk k gt)).elim
    exact mo s.index t.index s.height t.height (eq.symm ▸ si) s.edge t.edge
  have kδ := mo k t.index κ t.height kt edge t.edge
  obtain_dep ⟨w,_,hw,wκ,reg,_,_,_⟩ := h.woodin k κ edge
  have we := Z.1.eq_of_same_members w ω (fun x => ⟨hw.2 ω h.omega.1 x,h.omega.2 w hw.1 x⟩)
  have kω : M.mem ω κ := we ▸ wκ
  have inf : M.IsInfiniteCardinal I ω κ := ⟨reg.1,
    ZF.exists_inclusionInjection Z I (reg.1.1.transitive.memberSubset kω)⟩
  have size := large.stage.bound_l Z h.omega lw inf (fun i α hi ep =>
    reg.1.1.transitive.memberSubset (mo i k α κ (lk i hi) ep edge))
  obtain_dep ⟨Y,family⟩ := dense_family_l Z C' R' C'
  obtain_dep ⟨N,power⟩ := ZF.exists_powerSet Z C'
  obtain_dep ⟨w',_,hw',wt,regt,strong,_,_⟩ := h.woodin t.index t.height t.edge
  have w'e := Z.1.eq_of_same_members w' ω (fun x => ⟨hw'.2 ω h.omega.1 x,h.omega.2 w' hw'.1 x⟩)
  obtain_dep ⟨μ,hμ,np⟩ := ZF.strong_power_bound_l I Z strong kδ size power
  obtain ⟨ι,ip⟩ := ZF.exists_inclusionInjection Z I (fun v hv => (power v).mpr (fun x hx => ((family v).mp hv).1 x hx |>.1))
  obtain ⟨f₀,hf₀⟩ := np
  have ys := ZF.exists_compositionInjection Z I ip hf₀
  obtain_dep ⟨_,j,H₀,gnd,hH₀,HH⟩ := low.raise_l hZFC h st
  let g := h.low_generic_l hZFC t
  let O := ct_order_l Z t.carrier t.order
  let F := extension_l M Z t.conditions t.relation t.conditions (fun p => M.mem p t.conditions ∧ G p)
  let zF := preserves_zf_l O Z g
  obtain_dep ⟨r,gr⟩ := g.inhabited
  obtain_dep ⟨u,ck,uf,ui⟩ := check_map_l O Z g gr
  have ju : u = j := funext fun x => (gval_check_map_l O Z g gr u ck x (j x)).mp (gnd x)
  subst u
  have jC : F.MemberSubset H₀ (j C) := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := (uf B x).mp (hH₀ x hx)
    exact (image_member_l j ui uf).mpr ((image_member_l e ei ef).mp (gen.proper (e v) ((HH v).mpr hx)).1)
  have hwF := image_omega_l (hEN := zF.1) j ui uf Z (internal_foundation_l O Z g) h.omega
    (fun A => KP.difference_exists_d (ZF.modelsKP zF) A (j ω))
  obtain_dep ⟨f,hf⟩ := ct_old_ordinal_count_l hZFC h.omega (w'e ▸ wt) regt.isLimitOrdinal t.rank hμ
    t.carrier t.order g j ui uf gnd
  obtain ⟨g₀,hg₀⟩ := ys
  have count := ZF.exists_compositionInjection zF (kp_pair_l (ZF.modelsKP zF))
    (image_injection_l j ui uf hg₀) hf
  have first := gen.ground_global_l Z z.1 e ei ef (small.stage.order_l Z)
    (fun v vd => (pow v).mpr fun x hx => (vd.1 x hx).1)
  have first' : Generic_d M C R₀ C (fun p => F.mem (j p) H₀) := by
    have eq := funext fun p => propext (HH p)
    exact eq ▸ first
  obtain_dep ⟨H₁,dH₁,gH₁,proj⟩ := small.stage.extend_in_l Z large.stage nl family zF j ui uf hwF
    (ZFDC.dc_l (ZFC.models_zfdc_l (preserves_zfc_l O hZFC g)) hwF) count jC first' dp cd ((HH c).mp hc)
  have own : F.MemberSubset H₁ (j B) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := (uf C' x).mp (gH₁.proper x hx).1
    exact (image_member_l j ui uf).mpr ((product.conditions v).mpr ⟨l,lw,(large.stage.conditions v).mp hv⟩)
  -- 将已经在真实低塔中生成的滤子逐条件读回共同偏序。
  obtain_dep ⟨A,prod⟩ := ZF.exists_cartesianProduct Z I B t.conditions
  obtain_dep ⟨F₀,_,read⟩ := (ct_subset_tables_l Z prod (fun _ h => h) O g j gnd).1 H₁ own
  let ψ : UnarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 1) (.conj (.mem .newest (.bound 3))
      (rd_entry0_m (.bound 1) .newest (.bound 4))) }
  let σ : Env E 3 := ⟨fun i => [Ht,e t.conditions,e F₀].get i,fun _ => Ht⟩
  have sat x : ψ.denote σ x ↔ ∃ p, E.mem p Ht ∧ E.mem p (e t.conditions) ∧ Rd_entry_d x p (e F₀) := by
    simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff,rd_entry0_sat_l z.1]
    rfl
  obtain_dep ⟨H',sep⟩ := ZF.separation_exists_d z ψ σ (e B)
  have ee := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) z.1
  have em {a b} : E.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  have trace x : E.mem (e x) H' ↔ F.mem (j x) H₁ := by
    apply ((sep _).trans (and_congr_right fun _ => sat _)).trans
    apply Iff.trans _ (read x).symm
    refine and_congr em ⟨?_,?_⟩
    · rintro ⟨q,qH,qQ,xq⟩
      obtain ⟨r,gr,rfl⟩ := (hits q).mp qH
      exact ⟨r,⟨em.mp qQ,gr⟩,(ee _ _ _).mpr xq⟩
    · rintro ⟨r,⟨rQ,gr⟩,xr⟩
      exact ⟨e r,(hits _).mpr ⟨r,gr,rfl⟩,em.mpr rQ,(ee _ _ _).mp xr⟩
  have final := gH₁.ground_global_l Z zF.1 j ui uf (large.stage.order_l Z) (fun D hD => (family D).mpr hD)
  have final' : Generic_d M C' R' C' (fun q => E.mem (e q) H') := by
    have eq := funext fun r => propext (trace r)
    exact eq.symm ▸ final
  have sub' : E.MemberSubset H' (e B) := fun x hx => ((sep x).mp hx).1
  have mem' x : E.mem x H' ↔ ∃ r, E.mem (e r) H' ∧ e r = x := by
    constructor
    · intro hx
      obtain ⟨r,_,rfl⟩ := (ef B x).mp (sub' x hx)
      exact ⟨r,hx,rfl⟩
    · rintro ⟨r,hr,rfl⟩
      exact hr
  obtain_dep ⟨D',pd⟩ := ZF.exists_powerSet Z C'
  obtain_dep ⟨q,qp⟩ := (kp_pair_l (ZF.modelsKP z)).total (e l) H'
  have qS := (poset.conditions q).mpr ⟨l,C',R',b',D',H',lw,large,pd,qp,
    image_gset_l Z z.1 e ei ef final' mem',t,sub',j,H₁,gnd,own,trace⟩
  have project x : E.mem x H ↔ E.mem x (e C) ∧ ∃ y, E.mem y H' ∧ Entry_d E y x (e T) := by
    constructor
    · intro hx
      obtain ⟨b,bC,rfl⟩ := (ef C x).mp (gen.proper x hx).1
      obtain_dep ⟨c,hc,cb⟩ := (proj b bC).mp ((HH b).mp hx)
      have cB := (product.conditions c).mpr ⟨l,lw,(large.stage.conditions c).mp (final.proper c hc).1⟩
      have bB := (product.conditions b).mpr ⟨n,nw,
        (small.stage.conditions b).mp bC⟩
      exact ⟨em.mpr bC,e c,(trace c).mpr hc,(ee _ _ _).mp ((product.order c b).mpr ⟨cB,bB,cb⟩)⟩
    · rintro ⟨hx,y,hy,yx⟩
      obtain ⟨b,bC,rfl⟩ := (ef C x).mp hx
      obtain ⟨c,_,rfl⟩ := (ef B y).mp (sub' y hy)
      exact (HH b).mpr ((proj b bC).mpr ⟨c,(trace c).mp hy,((product.order c b).mp ((ee _ _ _).mpr yx)).2.2⟩)
  exact ⟨q,H',(poset.edges q p).mpr ⟨qS,pS,l,n,C,R₀,b,H',H,qp,pair,nl,small,project⟩,qp,(trace d).mpr dH₁⟩

private theorem cc_accept_dense_l (z : E.Models ZF) {e : M.Domain → E.Domain}
    (ei : Function.Injective e) (ef : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {Ht : E.Domain} (hits : ∀ x, E.mem x Ht ↔ ∃ p, G p ∧ e p = x)
    (inc : ∀ i j δ ε, M.SuccessorOf j i → Rd_entry_d i δ η → Rd_entry_d j ε η → M.mem δ ε)
    {B T D : M.Domain} (product : Fp_product_d Z ω η B T) {S V : E.Domain}
    (poset : Cc_poset_d hZFC e G ω η B T S V) (dense : Dense_set_d M B T B D)
    {p : E.Domain} (hp : E.mem p S) :
    ∃ q H d n C R₀ b, Entry_d E q p V ∧ KPair_d E q (e n) H ∧
      Fp_stage_d Z ω η n C R₀ b ∧ M.mem d C ∧ M.mem d D ∧ E.mem (e d) H := by
  obtain_dep ⟨n,C,R₀,b,A,H,hn,stage,pow,pair,gH,s,low⟩ := (poset.conditions p).mp hp
  have old := gH.ground_global_l Z z.1 e ei ef (stage.stage.order_l Z)
    (fun v dense => (pow v).mpr (fun x hx => (dense.1 x hx).1))
  let φ : UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1)
      (Formula.isRestriction kpair_convention_l (.bound 1) .newest (.bound 3)) }
  let σ : Env M 2 := ⟨fun i => [D,n].get i,fun _ => n⟩
  have read q : φ.denote σ q ↔ ∃ d, M.mem d D ∧ M.IsRestrictionOf I q d n := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_isRestriction_iff (I)]
    rfl
  obtain_dep ⟨Q,sep⟩ := ZF.separation_exists_d Z φ σ C
  obtain ⟨p₀,gp₀⟩ := old.inhabited
  obtain_dep ⟨c,hc,cQ⟩ := old.meets p₀ gp₀ Q (by
    intro r hr
    have fr := (stage.stage.conditions r).mp hr.1
    have rB := (product.conditions r).mpr ⟨n,hn,fr⟩
    obtain_dep ⟨d,dr,dD⟩ := dense.2 r rB (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) B (eq ▸ rB))
    obtain_dep ⟨l,hl,fd⟩ := (product.conditions d).mp dr.1
    have le := ((product.order d r).mp dr.2.2).2.2
    have sub := le.domain_l I fd fr
    obtain_dep ⟨c,cut,fc⟩ := fd.restrict_l Z sub
    have cC := (stage.stage.conditions c).mpr fc
    have cr : Fp_le_d I c r := by
      intro i x ix
      obtain_dep ⟨y,iy,xy⟩ := le i x ix
      exact ⟨y,(cut.2 i y).mpr ⟨(fr.domain i).mpr ⟨x,ix⟩,iy⟩,xy⟩
    exact ⟨c,⟨cC,fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) C (eq ▸ cC),
      (stage.stage.order c r).mpr ⟨cC,hr.1,cr⟩⟩,(sep c).mpr ⟨cC,(read c).mpr ⟨d,dD,cut⟩⟩⟩)
  obtain_dep ⟨d,dD,cut⟩ := (read c).mp ((sep c).mp cQ).2
  obtain_dep ⟨l,hl,fd⟩ := (product.conditions d).mp (dense.1 d dD).1
  have fc := (stage.stage.conditions c).mp (old.proper c hc).1
  have sub : M.MemberSubset n l := by
    intro i hi
    obtain_dep ⟨x,ix⟩ := (fc.domain i).mp hi
    exact (fd.domain i).mpr ⟨x,((cut.2 i x).mp ix).2⟩
  obtain_dep ⟨C',R',b',large⟩ := product.stage_l Z h.omega hl h.heights
  have dC := (large.stage.conditions d).mpr fd
  obtain_dep ⟨q,H',qp,pair',gd⟩ := cc_extend_l hZFC h z ei ef hits inc product poset hp pair
    stage pow gH low large sub hn hl dC cut hc
  exact_pack ⟨q,H',d,l,C',R',b',qp,pair',large,dC,dD,gd⟩

/-- 任何已接受前缀的较短限制本身仍是共同偏序的条件，且保留同一个低塔来源。 -/
private theorem cc_project_condition_l (z : E.Models ZF) {e : M.Domain → E.Domain}
    (ei : Function.Injective e) (ef : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {B T : M.Domain} (product : Fp_product_d Z ω η B T) {S V : E.Domain}
    (poset : Cc_poset_d hZFC e G ω η B T S V)
    {q H : E.Domain} {n l C R₀ b C' R' b' : M.Domain} (qS : E.mem q S) (pair : KPair_d E q (e l) H)
    (large : Fp_stage_d Z ω η l C' R' b') (small : Fp_stage_d Z ω η n C R₀ b)
    (nw : M.mem n ω) (nl : M.MemberSubset n l) :
    ∃ p H', Entry_d E q p V ∧ KPair_d E p (e n) H' := by
  obtain_dep ⟨l',Q,F,d,D,J,hl,stage,pow,pair',gh,t,sub,j,y,base,yB,tr⟩ := (poset.conditions q).mp qS
  obtain_dep ⟨el,ej⟩ := kpair_injective_l E pair' pair
  have el' := ei el
  subst l' J
  obtain_dep ⟨eq,eR,eb⟩ := stage.unique_l Z large
  subst Q F d
  let O := ct_order_l Z t.carrier t.order
  let gt := h.low_generic_l hZFC t
  let E₀ := extension_l M Z t.conditions t.relation t.conditions (fun p => M.mem p t.conditions ∧ G p)
  have Z₀ := preserves_zf_l O Z gt
  obtain_dep ⟨p,gp⟩ := gt.inhabited
  obtain_dep ⟨j',checks,jf,ji⟩ := check_map_l O Z gt gp
  have eq : j' = j := funext fun x => (gval_check_map_l O Z gt gp j' checks x (j x)).mp (base x)
  subst j'
  obtain_dep ⟨H',project⟩ := fp_filter_project_l (ZF.modelsKP z) (e C) (e T) H
  obtain_dep ⟨y',value⟩ := fp_filter_project_l (ZF.modelsKP Z₀) (j C) (j T) y
  have subC : M.MemberSubset C B := fun p hp =>
    (product.conditions p).mpr ⟨n,nw,(small.stage.conditions p).mp hp⟩
  have ee := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) z.1
  have je := image_entry_iff_l j ji jf (KP.exists_pair (ZF.modelsKP Z)) Z₀.1
  have read c : E.mem (e c) H' ↔ M.mem c C ∧ ∃ p, E.mem (e p) H ∧ Entry_d M p c T := by
    apply (project _).trans
    refine and_congr (image_member_l e ei ef) ⟨?_,?_⟩
    · rintro ⟨p,hp,pc⟩
      obtain ⟨q,_,rfl⟩ := (ef B p).mp (sub p hp)
      exact ⟨q,hp,(ee _ _ _).mpr pc⟩
    · rintro ⟨p,hp,pc⟩
      exact ⟨e p,hp,(ee _ _ _).mp pc⟩
  have keep c : E.mem (e c) H' ↔ E₀.mem (j c) y' := by
    apply (read c).trans
    apply Iff.trans _ (value _).symm
    refine and_congr (image_member_l j ji jf).symm ⟨?_,?_⟩
    · rintro ⟨p,hp,pc⟩
      exact ⟨j p,(tr p).mp hp,(je _ _ _).mp pc⟩
    · rintro ⟨p,hp,pc⟩
      obtain ⟨q,_,rfl⟩ := (jf B p).mp (yB p hp)
      exact ⟨q,(tr q).mpr hp,(je _ _ _).mpr pc⟩
  have actual := gh.ground_global_l Z z.1 e ei ef (large.stage.order_l Z)
    (fun D hD => (pow D).mpr (fun p hp => (hD.1 p hp).1))
  have equal : Fp_project_d I C (fun p => E.mem (e p) H) = (fun p => E.mem (e p) H') := by
    funext c
    apply propext
    apply Iff.trans _ (read c).symm
    apply and_congr_right
    intro hc
    exact ⟨fun ⟨p,hp,pc⟩ => ⟨p,hp,(product.order p c).mpr
      ⟨(product.conditions p).mpr ⟨l,hl,(large.stage.conditions p).mp (actual.proper p hp).1⟩,subC c hc,pc⟩⟩,
      fun ⟨p,hp,pc⟩ => ⟨p,hp,((product.order p c).mp pc).2.2⟩⟩
  have gen := equal ▸ small.stage.project_generic_l Z large.stage nl actual
  have em x : E.mem x H' ↔ ∃ p, E.mem (e p) H' ∧ e p = x := by
    constructor
    · intro hx
      obtain ⟨p,_,rfl⟩ := (ef C x).mp ((project x).mp hx).1
      exact ⟨p,hx,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact hp
  obtain_dep ⟨D',power⟩ := ZF.exists_powerSet Z C
  obtain_dep ⟨p,pp⟩ := (kp_pair_l (ZF.modelsKP z)).total (e n) H'
  have pS := (poset.conditions p).mpr ⟨n,C,R₀,b,D',H',nw,small,power,pp,
    image_gset_l Z z.1 e ei ef gen em,t,
      (fun x hx => (image_subset_iff_l e ei ef).mpr subC x ((project x).mp hx).1),j,y',base,
      (fun x hx => (image_subset_iff_l j ji jf).mpr subC x ((value x).mp hx).1),keep⟩
  exact ⟨p,H',(poset.edges q p).mpr ⟨qS,pS,l,n,C,R₀,b,H,H',pair,pp,nl,small,project⟩,pp⟩

private set_predicate Cc_hit_d / cc_hit_m (D p) in M :=
  ⟪∃ n H, kpair0_sat_l(p, n, H) ∧ (∃ d ∈ H, d ∈ D)⟫

/-- 同一个外层并对原地面全乘积泛型。每个地面稠密集在共同偏序上形成实际捕获稠密集。 -/
theorem cc_union_generic_l (z : E.Models ZF) {e : M.Domain → E.Domain}
    (ei : Function.Injective e) (ef : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {Ht : E.Domain} (hits : ∀ x, E.mem x Ht ↔ ∃ p, G p ∧ e p = x)
    (inc : ∀ i j δ ε, M.SuccessorOf j i → Rd_entry_d i δ η → Rd_entry_d j ε η → M.mem δ ε)
    {B T : M.Domain} (product : Fp_product_d Z ω η B T) {S V : E.Domain}
    (poset : Cc_poset_d hZFC e G ω η B T S V) {g : E.Domain → Prop}
    (gen : Generic_d E S V S g) :
    let F := extension_l E z S V S g
    ∃ j : E.Domain → F.Domain, Function.Injective j ∧
      (∀ a x, F.mem x (j a) ↔ ∃ y, E.mem y a ∧ j y = x) ∧
      (∀ a, Gval_d E S V S g a (j a)) ∧
      ∃ H, F.MemberSubset H (j (e B)) ∧
        Generic_d M B T B (fun p => F.mem (j (e p)) H) ∧
        (∀ a : M.Domain, F.mem (j (e a)) H ↔ ∃ (p h : E.Domain) (n r : M.Domain),
          g p ∧ KPair_d E p (e n) h ∧ E.mem (e r) h ∧ Entry_d M r a T) ∧
        (∀ (p h : E.Domain) (n C R₀ b : M.Domain), g p → KPair_d E p (e n) h →
          Fp_stage_d Z ω η n C R₀ b → ∀ x, F.mem x (j (e C)) → (F.mem x H ↔ F.mem x (j h))) ∧
        ∀ n, M.mem n ω → ∃ p H₀ C R₀ b, g p ∧ KPair_d E p (e n) H₀ ∧ Fp_stage_d Z ω η n C R₀ b := by
  let F := extension_l E z S V S g
  have zF := preserves_zf_l poset.order z gen
  obtain_dep ⟨j,ji,jf,gnd,H,sub,read,filter,restrict⟩ := poset.union_filter_l hZFC z ei ef product gen
  let k := j ∘ e
  have ki : Function.Injective k := ji.comp ei
  have kf A x : F.mem x (k A) ↔ ∃ a, M.mem a A ∧ k a = x := by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := (jf (e A) x).mp hx
      obtain ⟨a,ha,rfl⟩ := (ef A y).mp hy
      exact ⟨a,ha,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact (jf (e A) (k a)).mpr ⟨e a,(ef A (e a)).mpr ⟨a,ha,rfl⟩,rfl⟩
  have meet D (hd : Dense_set_d M B T B D) : ∃ q H₀ d l P R₀ b, g q ∧ KPair_d E q (e l) H₀ ∧
      Fp_stage_d Z ω η l P R₀ b ∧ M.mem d P ∧ M.mem d D ∧ F.mem (k d) H := by
    let φ : UnarySchema 1 := { code := closedₛ cc_hit_m (.bound 1) .newest }
    let σ : Env E 1 := ⟨fun _ => e D,fun _ => e D⟩
    have sat p : φ.denote σ p ↔ ∃ n H, KPair_d E p n H ∧ ∃ d, E.mem d H ∧ E.mem d (e D) := by
      simp only [φ,cc_hit_m,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
        Formula.satisfies_existsMem_iff,Formula.satisfies_mem_iff,kpair0_sat_l z.1,Definitional.Term.eval_weaken]
      rfl
    obtain_dep ⟨C,sep⟩ := ZF.separation_exists_d z φ σ S
    obtain_dep ⟨p,gp⟩ := gen.inhabited
    obtain_dep ⟨q,gq,qC⟩ := gen.meets p gp C (by
      intro r hr
      obtain_dep ⟨q,H,d,n,P,R₀,b,qr,pair,stage,dP,dD,dH⟩ :=
        cc_accept_dense_l hZFC h z ei ef hits inc product poset hd hr.1
      have qS := ((poset.edges q r).mp qr).1
      exact ⟨q,⟨qS,fun eq => KP.mem_irrefl_d (ZF.modelsKP z) S (eq ▸ qS),qr⟩,
        (sep q).mpr ⟨qS,(sat q).mpr ⟨e n,H,pair,e d,dH,(image_member_l e ei ef).mpr dD⟩⟩⟩)
    obtain_dep ⟨n,H₀,pair,x,hx,xd⟩ := (sat q).mp ((sep q).mp qC).2
    obtain_dep ⟨l,P,R₀,b,A,H₁,_,stage,_,pair',gH,_⟩ := (poset.conditions q).mp (gen.proper q gq).1
    obtain ⟨_,rfl⟩ := kpair_injective_l E pair' pair
    obtain ⟨d,dD,rfl⟩ := (ef D x).mp xd
    have dP := (gH.proper (e d) hx).1
    exact_pack ⟨q,H₁,d,l,P,R₀,b,gq,pair',stage,(image_member_l e ei ef).mp dP,dD,
      (restrict q H₁ l P R₀ b gq pair' stage _ ((image_member_l j ji jf).mpr dP)).mpr
        ((image_member_l j ji jf).mpr hx)⟩
  obtain_dep ⟨D,family⟩ := dense_family_l Z B T B
  have gH := (filter (k D)).mpr (by
    intro p hp X hx _
    obtain ⟨D₀,hD,rfl⟩ := (kf D X).mp hx
    obtain_dep ⟨_,_,r,_,_,_,_,_,_,_,_,rD,rH⟩ := meet D₀ ((family D₀).mp hD)
    exact ⟨k r,rH,(image_member_l k ki kf).mpr rD⟩)
  refine_pack ⟨j,ji,jf,gnd,H,sub,gH.ground_global_l Z zF.1 k ki kf (product.order_l Z)
    (fun D hd => (family D).mpr hd),read,restrict,?_⟩
  intro n hn
  let φ : UnarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 1) (.conj (Formula.subset (.bound 4) .newest)
      (fp_at_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 3) .newest (.bound 1))) }
  let σ : Env M 3 := ⟨fun i => [ω,η,n].get i,fun _ => n⟩
  have sat p : φ.denote σ p ↔ ∃ l, M.mem l ω ∧ M.MemberSubset n l ∧ Fp_at_d I ω η l p := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_subset_iff,fp_at_sat_l (I) Z.1]
    rfl
  obtain_dep ⟨D,sep⟩ := ZF.separation_exists_d Z φ σ B
  have dense : Dense_set_d M B T B D := by
    refine ⟨fun p hp => ⟨((sep p).mp hp).1,
      fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) B (eq ▸ ((sep p).mp hp).1)⟩,?_⟩
    intro p hp pos
    obtain_dep ⟨l,hl,fp⟩ := (product.conditions p).mp hp
    have stay (nl : M.MemberSubset n l) : ∃ q, Below_d M B T B q p ∧ M.mem q D :=
      ⟨p,below_refl_l (product.order_l Z) hp pos,(sep p).mpr ⟨hp,(sat p).mpr ⟨l,hl,nl,fp⟩⟩⟩
    rcases (h.omega.isOrdinal (ZF.modelsKP Z)).wellOrder.linear.compare n hn l hl with eq | lt | gt
    · exact stay (fun x hx => (eq x).mp hx)
    · exact stay ((h.omega.members_areOrdinals (ZF.modelsKP Z) l hl).transitive n lt)
    · obtain_dep ⟨q,fq,_,qp⟩ := fp.pad_l Z h.omega hn h.heights
        ((h.omega.members_areOrdinals (ZF.modelsKP Z) n hn).transitive l gt)
      have qB := (product.conditions q).mpr ⟨n,hn,fq⟩
      exact ⟨q,⟨qB,fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) B (eq ▸ qB),(product.order q p).mpr ⟨qB,hp,qp⟩⟩,
        (sep q).mpr ⟨qB,(sat q).mpr ⟨n,hn,fun _ h => h,fq⟩⟩⟩
  obtain_dep ⟨p,H₀,d,l,C,R₀,b,gp,pair,stage,dC,dD,_⟩ := meet D dense
  obtain_dep ⟨l',_,nl',fd⟩ := (sat d).mp ((sep d).mp dD).2
  have eq := fd.domain.eq Z.1 ((stage.stage.conditions d).mp dC).domain
  obtain_dep ⟨C',R',b',small⟩ := product.stage_l Z h.omega hn h.heights
  obtain_dep ⟨q,H₁,pq,ph⟩ := cc_project_condition_l hZFC h z ei ef product poset
    (gen.proper p gp).1 pair stage small hn (eq ▸ nl')
  exact_pack ⟨q,H₁,C',R',b',gen.upward p q gp ((poset.edges p q).mp pq).2.1 pq,ph,small⟩

end YesMetaZFC.SetTheory.Stationary






