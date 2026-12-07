import YesMetaZFC.SetTheory.Stationary.CountableRankCollapse
import YesMetaZFC.SetTheory.Stationary.FullBoundedGeneric

/-! # 同一 P 中重建低塔的有界代表商 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)

include h in
/-- 所有实际低塔的条件并是同一个地面低秩集合。 -/
theorem Cr_context_d.carrier_union_l :
    ∃ Q, M.mem Q W ∧ M.MemberSubset Q K ∧
      ∀ p, M.mem p Q ↔ ∃ s : Cr_stage_m Z ω η, M.mem p s.conditions := by
  obtain_dep ⟨B,F,power,fn,read⟩ := ct_family_exists_l I Z h.heights h.boundRank h.bound
  obtain_dep ⟨A,ran⟩ := ZF.exists_range_of_setFunction Z I fn.1 fn.2.1
  obtain_dep ⟨Q,union⟩ := KP.exists_union (ZF.modelsKP Z) A
  have sub : M.MemberSubset Q K := by
    intro p hp
    obtain_dep ⟨C,hC,hp⟩ := (union p).mp hp
    obtain_dep ⟨j,jC⟩ := (ran C).mp hC
    exact (power C).mp (fn.output_mem_of_pairMember jC) p hp
  refine ⟨Q,v_subset_mem_l I h.rank (ZF.v_mem_l I Z h.boundRank h.rank h.below) sub,sub,fun p => ⟨?_,?_⟩⟩
  · intro hp
    obtain_dep ⟨C,hC,pc⟩ := (union p).mp hp
    obtain_dep ⟨j,jC⟩ := (ran C).mp hC
    obtain_dep ⟨δ,V,hδ,rank,carrier⟩ := (read j C).mp jC
    obtain_dep ⟨S,ord⟩ := ct_order_exists_l Z carrier
    exact ⟨⟨j,δ,V,C,S,hδ,rank,carrier,ord.1⟩,pc⟩
  · rintro ⟨s,hp⟩
    have edge := (read s.index s.conditions).mpr ⟨s.height,s.set,s.edge,s.rank,s.carrier⟩
    exact (union p).mpr ⟨s.conditions,(ran _).mpr ⟨s.index,edge⟩,hp⟩

include h in
/-- 每个原子判定在两个代表共同所在的实际低塔中已有见证。 -/
private theorem cr_low_atom_l {Q B : M.Domain}
    (cover : ∀ p, M.mem p Q ↔ ∃ t : Cr_stage_m Z ω η, M.mem p t.conditions)
    (k : Bool) (r s : Ft_rep_m I G) (hr : M.mem r.condition Q) (hs : M.mem s.condition Q)
    (fr : Fn0_d r.condition B r.graph) (fs : Fn0_d s.condition B s.graph) :
    (∃ p, (M.mem p Q ∧ G p) ∧ Fe_compare_d k B p r.graph s.graph) ↔ Ft_atom_d I (Fe_rel_d k) r s := by
  constructor
  · rintro ⟨p,⟨_,hp⟩,cmp⟩
    exact ⟨p,hp,(fe_compare_read_l Z k fr fs).mp cmp⟩
  · intro high
    obtain_dep ⟨a,ha⟩ := (cover _).mp hr
    obtain_dep ⟨b,hb⟩ := (cover _).mp hs
    obtain_dep ⟨t,suba,subb⟩ := cr_stage_common_l Z a b
    let gt := h.low_generic_l hZFC t
    let r₀ : Ft_rep_m I (fun p => M.mem p t.conditions ∧ G p) :=
      ⟨r.condition,r.support,r.union,r.graph,r.function,r.domain,⟨suba _ ha,r.generic⟩⟩
    let s₀ : Ft_rep_m I (fun p => M.mem p t.conditions ∧ G p) :=
      ⟨s.condition,s.support,s.union,s.graph,s.function,s.domain,⟨subb _ hb,s.generic⟩⟩
    have er : ct_factor_rep_l Z r₀ = r := by cases r; rfl
    have es : ct_factor_rep_l Z s₀ = s := by cases s; rfl
    have low : Ft_atom_d I (Fe_rel_d k) r₀ s₀ := by
      cases k
      · have m := (ft_class_member_l Z h.order h.generic r s).mpr high
        rw [← er,← es,← ct_factor_class_l Z t.order gt h.order h.generic,
          ← ct_factor_class_l Z t.order gt h.order h.generic] at m
        exact (ft_class_member_l Z t.order gt r₀ s₀).mp
          ((ct_factor_member_l Z t.order gt h.order h.generic h.omega t.rank t.carrier h.carrier ..).mp m)
      · have eq := (ft_class_eq_l Z h.order h.generic r s).mpr high
        rw [← er,← es,← ct_factor_class_l Z t.order gt h.order h.generic,
          ← ct_factor_class_l Z t.order gt h.order h.generic] at eq
        exact (ft_class_eq_l Z t.order gt r₀ s₀).mp
          (ct_factor_injective_l Z t.order gt h.order h.generic h.omega t.rank t.carrier h.carrier eq)
    obtain_dep ⟨p,⟨pT,gp⟩,cmp⟩ := low
    exact ⟨p,⟨(cover p).mpr ⟨t,pT⟩,gp⟩,(fe_compare_read_l Z k fr fs).mpr cmp⟩

/-- 比较表的对角、行幂集和函数图分别控制其秩。 -/
private theorem cr_table_rank_l {m W B Q J X Y T : M.Domain} {k : Bool} (rank : V_d I m W)
    (lim : M.IsLimitOrdinal m) (qW : M.mem Q W) (jW : M.mem J W)
    (table : Fe_table_d k B Q J X Y T) : M.mem T W := by
  have xW := ZF.v_product_mem_l I Z rank lim jW jW (show M.IsCartesianProduct I X J J from table.1)
  have yW := v_power_mem_l I rank lim qW table.2.1
  obtain_dep ⟨S,prod⟩ := ZF.exists_cartesianProduct Z I X Y
  exact v_subset_mem_l I rank (ZF.v_product_mem_l I Z rank lim xW yW prod)
    (fun p hp => (prod p).mpr (table.2.2.1.1 p hp))

private theorem cr_selected_image_l {L : Structure} (zL : L.Models KP) (zE : E.Models ZF)
    (v : L.Domain → E.Domain) (vi : Function.Injective v)
    (vf : ∀ a x, E.mem x (v a) ↔ ∃ b, L.mem b a ∧ v b = x)
    {H T X Y f g : L.Domain} (fn : Fn0_d X Y T) :
    Fe_selected_d H T f g ↔ Fe_selected_d (v H) (v T) (v f) (v g) := by
  have ent := image_entry_iff_l v vi vf (KP.exists_pair zL) zE.1
  have mem {a b : L.Domain} : E.mem (v a) (v b) ↔ L.mem a b := image_member_l v vi vf
  constructor
  · rintro ⟨w,D,a,p,wd,ha,ad⟩
    exact_pack ⟨v w,v D,v a,image_kpair_l v vf p,(ent w D T).mp wd,mem.mpr ha,mem.mpr ad⟩
  · rintro ⟨w,D,a,p,wd,ha,ad⟩
    obtain_dep ⟨w,D,wd₀,rfl,rfl⟩ := (image_entries_l v vf (fn0_function_l zL fn).1.1 w D).mp wd
    obtain ⟨a,ha₀,rfl⟩ := (vf H a).mp ha
    exact_pack ⟨w,D,a,(image_kpair_iff_l zL zE.1 v vi vf).mpr p,wd₀,ha₀,mem.mp ad⟩

noncomputable def cr_bounded_rep_l {Q : M.Domain} {G : M.Domain → Prop}
    (r : Ft_rep_m I (fun p => M.mem p Q ∧ G p)) : Ft_rep_m I G :=
  ⟨r.condition,r.support,r.union,r.graph,r.function,r.domain,r.generic.2⟩

structure Cr_bounded_quotient_d (e : M.Domain → E.Domain) (B Q : M.Domain)
    (G : M.Domain → Prop) (A q C S : E.Domain) : Prop where
  reps : ∀ x, E.mem x A ↔ ∃ r : Ft_rep_m I (fun p => M.mem p Q ∧ G p),
    Fn0_d r.condition B r.graph ∧ e r.graph = x
  function : Fn0_d A C q
  range : ∀ c, E.mem c C ↔ ∃ x, Rd_entry_d x c q
  equality : ∀ (r s : Ft_rep_m I (fun p => M.mem p Q ∧ G p)) c d,
    Fn0_d r.condition B r.graph → Fn0_d s.condition B s.graph →
    Rd_entry_d (e r.graph) c q → Rd_entry_d (e s.graph) d q →
    (c = d ↔ Ft_eq_d I (cr_bounded_rep_l hZFC r) (cr_bounded_rep_l hZFC s))
  membership : ∀ (r s : Ft_rep_m I (fun p => M.mem p Q ∧ G p)) c d,
    Fn0_d r.condition B r.graph → Fn0_d s.condition B s.graph →
    Rd_entry_d (e r.graph) c q → Rd_entry_d (e s.graph) d q →
    (Rd_entry_d c d S ↔ Ft_mem_d I (cr_bounded_rep_l hZFC r) (cr_bounded_rep_l hZFC s))

include h in
/-- 两张地面比较表和有界泛型迹在 P 内形成同一个低塔商。
    商的判等及成员关系逐项回读原始塔。 -/
theorem cr_bounded_quotient_l (zE : E.Models ZF) {e : M.Domain → E.Domain}
    (ei : Function.Injective e) (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {B : M.Domain} (bW : M.mem B W) (lim : M.IsLimitOrdinal m)
    {V : E.Domain} (tr : E.TransitiveSet V) (fixed : E.MemberSubset (e W) V)
    {nv : Nonempty {x // E.mem x V}} (zV : (rt_model_l V nv).Models ZF)
    (trace : ∀ Q, M.mem Q W → ∃ H, E.mem H V ∧ ∀ x, E.mem x H ↔ ∃ p, M.mem p Q ∧ G p ∧ e p = x) :
    ∃ Q, (∀ p, M.mem p Q ↔ ∃ s : Cr_stage_m Z ω η, M.mem p s.conditions) ∧
      ∃ A q C L : (rt_model_l V nv).Domain,
        Cr_bounded_quotient_d hZFC e B Q G A.val q.val C.val L.val := by
  classical
  let P₀ := rt_model_l V nv
  let v : P₀.Domain → E.Domain := Subtype.val
  have vi : Function.Injective v := fun _ _ h => Subtype.ext h
  have vf a x : E.mem x (v a) ↔ ∃ b, P₀.mem b a ∧ v b = x :=
    ⟨fun hx => ⟨⟨x,tr a.val a.property x hx⟩,hx,rfl⟩,fun ⟨b,hb,eq⟩ => eq ▸ hb⟩
  let put (x : M.Domain) (hx : M.mem x W) : P₀.Domain := ⟨e x,fixed _ ((image_member_l e ei ef).mpr hx)⟩
  obtain_dep ⟨Q,qW,qK,cover⟩ := h.carrier_union_l hZFC
  obtain_dep ⟨H,hV,readH⟩ := trace Q qW
  let F : M.Domain → Prop := fun p => M.mem p Q ∧ G p
  have hit x : E.mem x H ↔ ∃ p, F p ∧ e p = x :=
    (readH x).trans ⟨fun ⟨p,hp,gp,eq⟩ => ⟨p,⟨hp,gp⟩,eq⟩,fun ⟨p,⟨hp,gp⟩,eq⟩ => ⟨p,hp,gp,eq⟩⟩
  obtain_dep ⟨D,prod⟩ := ZF.exists_cartesianProduct Z I K B
  obtain_dep ⟨J,pow⟩ := ZF.exists_powerSet Z D
  have kW := ZF.v_mem_l I Z h.boundRank h.rank h.below
  have jW := v_power_mem_l I h.rank lim (ZF.v_product_mem_l I Z h.rank lim kW bW prod) pow
  let J₀ := put J jW
  let B₀ := put B bW
  let H₀ : P₀.Domain := ⟨H,hV⟩
  obtain_dep ⟨A,allowed⟩ := fe_allowed_exists_l zV J₀ B₀ H₀
  have allowE : Fe_allowed_d (e J) (e B) H (v A) := by
    intro x
    constructor
    · intro hx
      let p : P₀.Domain := ⟨x,tr _ A.property x hx⟩
      obtain_dep ⟨pJ,a,ha,fn⟩ := (allowed p).mp hx
      exact ⟨pJ,v a,ha,(fe_fn_image_l zV.1 zE.1 v vi vf a B₀ p).mp fn⟩
    · rintro ⟨xJ,a,ha,fn⟩
      let p : P₀.Domain := ⟨x,tr _ J₀.property x xJ⟩
      let b : P₀.Domain := ⟨a,tr _ hV a ha⟩
      exact (allowed p).mpr ⟨xJ,b,ha,(fe_fn_image_l zV.1 zE.1 v vi vf b B₀ p).mpr fn⟩
  have repJ (r : Ft_rep_m I F) (fn : Fn0_d r.condition B r.graph) : M.mem r.graph J :=
    (pow _).mpr fun x hx => by
      obtain_dep ⟨a,ha,b,hb,pair⟩ := fn.1 x hx
      exact (prod x).mpr ⟨a,v_transitive_l I h.boundRank _ (qK _ r.generic.1) a ha,b,hb,pair⟩
  have rep x : E.mem x (v A) ↔ ∃ r : Ft_rep_m I F, Fn0_d r.condition B r.graph ∧ e r.graph = x := by
    constructor
    · intro hx
      obtain_dep ⟨r,_,fn,eq⟩ := fe_allowed_rep_l Z zE.1 e ei ef hit allowE hx
      exact ⟨r,fn,eq⟩
    · rintro ⟨r,fn,rfl⟩
      exact (fe_allowed_read_l Z.1 zE.1 e ei ef hit allowE r.graph).mpr ⟨repJ r fn,r.condition,r.generic,fn⟩
  let lift := cr_bounded_rep_l hZFC (Q := Q) (G := G)
  have atom (k : Bool) : ∃ S : P₀.Domain,
      (∀ x y, Rd_entry_d x y S → P₀.mem x A ∧ P₀.mem y A) ∧
      ∀ x y (r s : Ft_rep_m I F), e r.graph = v x → e s.graph = v y →
        Fn0_d r.condition B r.graph → Fn0_d s.condition B s.graph →
        (Rd_entry_d x y S ↔ Ft_atom_d I (Fe_rel_d k) (lift r) (lift s)) := by
    obtain_dep ⟨X,Y,T,table⟩ := fe_table_exists_l Z k B Q J
    have xW := ZF.v_product_mem_l I Z h.rank lim jW jW (show M.IsCartesianProduct I X J J from table.1)
    have yW := v_power_mem_l I h.rank lim qW table.2.1
    let T₀ := put T (cr_table_rank_l hZFC h.rank lim qW jW table)
    have fn : Fn0_d (put X xW) (put Y yW) T₀ :=
      (fe_fn_image_l zV.1 zE.1 v vi vf ..).mpr ((fe_fn_image_l Z.1 zE.1 e ei ef ..).mp table.2.2.1)
    obtain_dep ⟨S,_,law⟩ := fe_selected_relation_l zV A H₀ T₀
    refine ⟨S,fun x y edge => ⟨((law x y).mp edge).1,((law x y).mp edge).2.1⟩,?_⟩
    intro x y r s rx sy fr fs
    have hx : P₀.mem x A := (rep _).mpr ⟨r,fr,rx⟩
    have hy : P₀.mem y A := (rep _).mpr ⟨s,fs,sy⟩
    rw [law,and_iff_right hx,and_iff_right hy]
    apply (cr_selected_image_l (ZF.modelsKP zV) zE v vi vf fn).trans
    rw [← rx,← sy]
    exact (fe_selected_read_l Z zE.1 e ei ef hit table (fun _ hp => hp.1) (repJ r fr) (repJ s fs)).trans
      (cr_low_atom_l hZFC h cover k (lift r) (lift s) r.generic.1 s.generic.1 fr fs)
  obtain_dep ⟨S,sb,se⟩ := atom true
  obtain_dep ⟨D,_,dm⟩ := atom false
  have rq x (hx : P₀.mem x A) := (rep (v x)).mp hx
  have equiv : Qt_equiv_d A S := by
    constructor
    · intro x hx
      obtain_dep ⟨r,fr,rx⟩ := rq x hx
      exact (se x x r r rx rx fr fr).mpr (ft_eq_refl_l Z (lift r))
    · intro x y xy
      obtain_dep ⟨r,fr,rx⟩ := rq x (sb x y xy).1
      obtain_dep ⟨s,fs,sy⟩ := rq y (sb x y xy).2
      exact (se y x s r sy rx fs fr).mpr
        (Ft_eq_d.symm_l Z (show Ft_eq_d I (lift r) (lift s) from (se x y r s rx sy fr fs).mp xy))
    · intro x y w xy yw
      obtain_dep ⟨r,fr,rx⟩ := rq x (sb x y xy).1
      obtain_dep ⟨s,fs,sy⟩ := rq y (sb x y xy).2
      obtain_dep ⟨t,ft,tw⟩ := rq w (sb y w yw).2
      exact (se x w r t rx tw fr ft).mpr (Ft_eq_d.trans_l Z h.order h.generic
        (show Ft_eq_d I (lift r) (lift s) from (se x y r s rx sy fr fs).mp xy) ((se y w s t sy tw fs ft).mp yw))
  obtain_dep ⟨q,C,qt⟩ := qt_map_exists_l zV A S
  obtain_dep ⟨L,_,law⟩ := fe_quotient_relation_l zV q C D
  have ent := image_entry_iff_l v vi vf (KP.exists_pair (ZF.modelsKP zV)) zE.1
  have fn := (fe_fn_image_l zV.1 zE.1 v vi vf A C q).mp qt.function
  have ker (r s : Ft_rep_m I F) {x y c d : P₀.Domain} (rx : e r.graph = v x) (sy : e s.graph = v y)
      (fr : Fn0_d r.condition B r.graph) (fs : Fn0_d s.condition B s.graph)
      (xc : Rd_entry_d x c q) (yd : Rd_entry_d y d q) : c = d ↔ Ft_eq_d I (lift r) (lift s) :=
    (qt.kernel_l zV.1 equiv xc yd).trans (se x y r s rx sy fr fs)
  have edge (r : Ft_rep_m I F) {c : E.Domain}
      (rc : Rd_entry_d (e r.graph) c (v q)) :
      ∃ x d : P₀.Domain, e r.graph = v x ∧ v d = c ∧ Rd_entry_d x d q := by
    obtain_dep ⟨x,d,xd,rx,dc⟩ := (image_entries_l v vf (fn0_function_l (ZF.modelsKP zV) qt.function).1.1 _ _).mp rc
    exact ⟨x,d,rx.symm,dc,xd⟩
  refine_pack ⟨Q,cover,A,q,C,L,rep,fn,?_,?_,?_⟩
  · intro c
    constructor
    · intro hc
      obtain ⟨d,hd,rfl⟩ := (vf C c).mp hc
      obtain_dep ⟨x,xd⟩ := (qt.range d).mp hd
      exact ⟨v x,(ent x d q).mp xd⟩
    · rintro ⟨x,hx⟩
      exact (fn.bound_l hx).2
  · intro r s c d fr fs rc sd
    obtain_dep ⟨x,c,rx,rfl,xc⟩ := edge r rc
    obtain_dep ⟨y,d,sy,rfl,yd⟩ := edge s sd
    exact (⟨fun eq => vi eq,congrArg v⟩ : v c = v d ↔ c = d).trans
      (ker r s rx sy fr fs xc yd)
  · intro r s c d fr fs rc sd
    obtain_dep ⟨x,c,rx,rfl,xc⟩ := edge r rc
    obtain_dep ⟨y,d,sy,rfl,yd⟩ := edge s sd
    apply (ent c d L).symm.trans
    change Rd_entry_d c d L ↔ _
    rw [law,and_iff_right (qt.function.bound_l xc).2,and_iff_right (qt.function.bound_l yd).2]
    constructor
    · rintro ⟨x',y',x'c,y'd,xy⟩
      obtain_dep ⟨r',fr',rx'⟩ := rq x' (qt.function.bound_l x'c).1
      obtain_dep ⟨s',fs',sy'⟩ := rq y' (qt.function.bound_l y'd).1
      exact (ft_atom_congr_l Z h.order h.generic ((ker r' r rx' rx fr' fr x'c xc).mp rfl)
        ((ker s' s sy' sy fs' fs y'd yd).mp rfl)).mp ((dm x' y' r' s' rx' sy' fr' fs').mp xy)
    · intro rs
      exact ⟨x,y,xc,yd,(dm x y r s rx sy fr fs).mpr rs⟩

end YesMetaZFC.SetTheory.Stationary
