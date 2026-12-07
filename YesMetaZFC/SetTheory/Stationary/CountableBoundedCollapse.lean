import YesMetaZFC.SetTheory.Stationary.CountableBoundedQuotient
import YesMetaZFC.SetTheory.Stationary.CountableRankTrace

/-! # 有界低塔商的坍塌固定原秩坍塌值 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local_alias "N" => cr_structure_l hZFC h
local_alias "NZ" => ZFC.models_zf_l (cr_models_zfc_l hZFC h)
local_alias "k" => cr_to_high_l Z h.order h.generic ω η

/-- 在传递子模型中重做实际商的坍塌，坍塌集合和函数图都保持原值。 -/
private theorem cr_collapse_transitive_l (z : E.Models ZF) {V : E.Domain} (tr : E.TransitiveSet V)
    {nv : Nonempty {x // E.mem x V}} (zV : (rt_model_l V nv).Models ZF)
    {C S : (rt_model_l V nv).Domain} {Y F : E.Domain} (iso : Wc_iso_d C.val S.val Y F) :
    E.mem Y V ∧ E.mem F V := by
  let T := rt_model_l V nv
  let f : T.Domain → E.Domain := Subtype.val
  have fi : Function.Injective f := fun _ _ h => Subtype.ext h
  have ff a x : E.mem x (f a) ↔ ∃ b, T.mem b a ∧ f b = x :=
    ⟨fun hx => ⟨⟨x,tr a.val a.property x hx⟩,hx,rfl⟩,fun ⟨b,hb,eq⟩ => eq ▸ hb⟩
  have e := image_entry_iff_l f fi ff (KP.exists_pair (ZF.modelsKP zV)) z.1
  have wf : Wf_rel_d C S := by
    intro X hx ne
    have sub : E.MemberSubset X.val C.val := fun a ha => hx ⟨a,tr X.val X.property a ha⟩ ha
    have hX : ∃ a, E.mem a X.val := ne.elim fun b hb => ⟨b.val,hb⟩
    obtain_dep ⟨a,ha,min⟩ := iso.well_founded_l (ZF.modelsKP z) X.val sub hX
    exact ⟨⟨a,tr X.val X.property a ha⟩,ha,fun b hb ba => min b.val hb ((e _ _ S).mp ba)⟩
  have ext : Wc_ext_d C S := by
    intro a ha b hb same
    apply fi (iso.extensional_l z.1 (f a) ha (f b) hb ?_)
    intro s hs
    obtain ⟨d,hd,rfl⟩ := (ff C s).mp hs
    exact (e d a S).symm.trans ((same d hd).trans (e d b S))
  obtain_dep ⟨X,J,c⟩ := wc_iso_exists_l (ZF.modelsKP zV) (ZF.separates_l zV) wf ext
  let ρ : Env T 4 := ⟨fun i => [C,S,X,J].get i,fun _ => C⟩
  have outer : Wc_iso_d C.val S.val X.val J.val := (wc_iso_sat_l z.1 (image_env_l f ρ) ..).mp
    ((rt_model_delta_l tr nv (wc_iso_delta_l (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ρ).mp
      ((wc_iso_sat_l zV.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr c))
  exact ⟨(outer.unique_l z iso) ▸ X.property,(outer.graph_unique_l z iso) ▸ J.property⟩

private set_predicate Cr_slice_value_d / cr_slice_value_m (s x q₀ q₁ j f) in M :=
  ⟪∃ u v d, rd_entry0_sat_l(u, s, q₀) ∧ rd_entry0_sat_l(u, v, q₁) ∧
    rd_entry0_sat_l(d, v, j) ∧ rd_entry0_sat_l(d, x, f)⟫

include h in
/-- 在 P 内坍塌一个地面秩界所确定的低塔商，实际像等于原坍塌的同一秩片段。 -/
theorem cr_bounded_collapse_l (zE : E.Models ZF) (e : M.Domain → E.Domain)
    (ei : Function.Injective e) (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    (above : M.mem ω m) (reg : M.IsRegularCardinal I m) (strong : M.IsStrongLimitCardinal I m)
    {A q C S C₀ S₀ j D f V : E.Domain} (quot : Fe_quotient_d Z (G := G) e W A q C S)
    (lo : Wc_iso_d C₀ S₀ D f) (map : E.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP zE)) j C₀ C)
    {b s : (N).Domain} {B : M.Domain} (rel : Cr_rank_iso_d hZFC h e q j f D b)
    (ib : Cr_image_d hZFC h W b) (is : Cr_image_d hZFC h B s)
    (tb : (N).TransitiveSet b) (ts : (N).TransitiveSet s) (bW : M.mem B W)
    (tr : E.TransitiveSet V) (fixed : E.MemberSubset (e W) V)
    {nv : Nonempty {x // E.mem x V}} (zV : (rt_model_l V nv).Models ZF)
    (trace : ∀ Q, M.mem Q W → ∃ H, E.mem H V ∧ ∀ x, E.mem x H ↔ ∃ p, M.mem p Q ∧ G p ∧ e p = x) :
    ∃ Y, E.mem Y V ∧ ∀ x, E.mem x Y ↔ ∃ p, (N).mem p s ∧ Cr_rank_copy_d hZFC h e q j f p x := by
  have sub : M.MemberSubset B W := v_transitive_l I h.rank B bW
  have subN : (N).MemberSubset s b := tb s ((cr_image_member_l hZFC h is ib).mpr bW)
  obtain_dep ⟨Y,_,readY⟩ := cr_rank_trace_l hZFC h zE e ei ef above reg strong quot lo map rel is sub
  have trY : E.TransitiveSet Y := by
    intro x hx y hy
    obtain_dep ⟨p,ps,px⟩ := (readY x).mp hx
    obtain_dep ⟨r,ry⟩ := (rel.right y).mp (lo.transitive x ((rel.right x).mpr ⟨p,px⟩) y hy)
    exact (readY y).mpr ⟨r,ts p ps r ((rel.compare r p y x ry px).2.mpr hy),ry⟩
  obtain_dep ⟨Q,cover,A',q',C',S',low⟩ := cr_bounded_quotient_l hZFC h zE ei ef bW reg.isLimitOrdinal tr fixed zV trace
  let E₀ := kp_pair_l (ZF.modelsKP zE)
  let lift := cr_bounded_rep_l hZFC (Q := Q) (G := G)
  have bounded (r : Ft_rep_m I (fun p => M.mem p Q ∧ G p)) (fn : Fn0_d r.condition B r.graph) :
      Fe_bounded_d Z W (lift r) := by
    have hW := ((h.carrier r.condition).mp (h.generic.proper r.condition r.generic.2).1).1
    obtain_dep ⟨μ,hμ,small⟩ := ZFC.inaccessible_member_small_l hZFC h.omega above reg strong h.rank hW
    have fw := fn.mono_target_l sub
    obtain_dep ⟨_,_,_,graph⟩ := ZF.v_small_function_l Z reg hμ small hW h.rank (fn0_function_l (ZF.modelsKP Z) fw)
    exact ⟨graph,fw⟩
  have source (r : Ft_rep_m I (fun p => M.mem p Q ∧ G p)) (fn : Fn0_d r.condition B r.graph) :
      ∃ p : (N).Domain, (N).mem p s ∧ ft_class_l Z h.order h.generic (lift r) = (k) p := by
    obtain_dep ⟨t,rt⟩ := (cover r.condition).mp r.generic.1
    let a : Cr_rep_m Z ω η G := ⟨lift r,t.index,t.height,t.set,t.edge,t.rank,(t.carrier _).mp rt⟩
    let p : (N).Domain := Quotient.mk (cr_setoid_l Z h.order h.generic ω η) a
    have eq : ft_class_l Z h.order h.generic (lift r) = (k) p := rfl
    obtain_dep ⟨u,iu,pu⟩ := ft_representative_member_l Z h.order h.generic (lift r) (fn0_function_l (ZF.modelsKP Z) fn)
    have same := (ft_image_eq_l Z h.order h.generic (fun _ hq => ft_generic_point_l Z h.carrier h.generic hq) iu is).mpr rfl
    exact ⟨p,(cr_to_high_member_l Z h.order h.generic ω η p s).mp (eq ▸ same ▸ pu),eq⟩
  have represent {p : (N).Domain} (ps : (N).mem p s) :
      ∃ r : Ft_rep_m I (fun p => M.mem p Q ∧ G p), Fn0_d r.condition B r.graph ∧
        ft_class_l Z h.order h.generic (lift r) = (k) p := by
    obtain_dep ⟨t,r,rt,_,fn,eq⟩ := cr_rank_rep_l hZFC h above reg strong is sub ps
    exact ⟨⟨r.condition,r.support,r.union,r.graph,r.function,r.domain,⟨(cover _).mpr ⟨t,rt⟩,r.generic⟩⟩,fn,eq⟩
  let σ : Env E 4 := ⟨fun i => [q'.val,q,j,f].get i,fun _ => q⟩
  let φ : BinarySchema 4 := { code := closedₛ cr_slice_value_m (.bound 1) .newest (.bound 2) (.bound 3) (.bound 4) (.bound 5) }
  have sat c x : φ.denote σ c x ↔ ∃ u v t, Rd_entry_d u c q'.val ∧ Rd_entry_d u v q ∧
      Rd_entry_d t v j ∧ Rd_entry_d t x f := by
    simp only [φ,cr_slice_value_m,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l zE.1,Definitional.Term.eval_weaken]; rfl
  have decode {c x} (cx : φ.denote σ c x) :
      ∃ r : Ft_rep_m I (fun p => M.mem p Q ∧ G p), ∃ p : (N).Domain,
        Fn0_d r.condition B r.graph ∧ Rd_entry_d (e r.graph) c q'.val ∧
        ft_class_l Z h.order h.generic (lift r) = (k) p ∧ (N).mem p s ∧ Cr_rank_copy_d hZFC h e q j f p x := by
    obtain_dep ⟨u,v,t,uc,uv,tv,tx⟩ := (sat c x).mp cx
    obtain ⟨r,fn,rfl⟩ := (low.reps u).mp (low.function.bound_l uc).1
    obtain_dep ⟨p,ps,rp⟩ := source r fn
    exact_pack ⟨r,p,fn,uc,rp,ps,t,⟨v,tv,lift r,bounded r fn,rp,uv⟩,tx⟩
  have code {p : (N).Domain} {x c : E.Domain} (px : Cr_rank_copy_d hZFC h e q j f p x)
      (r : Ft_rep_m I (fun p => M.mem p Q ∧ G p)) (fn : Fn0_d r.condition B r.graph)
      (rp : ft_class_l Z h.order h.generic (lift r) = (k) p) (rc : Rd_entry_d (e r.graph) c q'.val) :
      φ.denote σ c x := by
    obtain_dep ⟨t,⟨u,tu,pc⟩,tx⟩ := px
    obtain_dep ⟨v,_,rv⟩ := quot.function.2.1 (e r.graph) ((quot.representatives _).mpr ⟨lift r,bounded r fn,rfl⟩)
    have pr : Fe_corresponds_d Z h.order h.generic e W q ((k) p) v := ⟨lift r,bounded r fn,rp,rv⟩
    have eq := (pr.equality_l Z h.order h.generic quot pc).mp rfl
    exact (sat c x).mpr ⟨e r.graph,v,t,rc,rv,eq.symm ▸ tu,tx⟩
  have compare {c d x y} (cx : φ.denote σ c x) (dy : φ.denote σ d y) :
      (c = d ↔ x = y) ∧ (Rd_entry_d c d S'.val ↔ E.mem x y) := by
    obtain_dep ⟨r,p,fr,rc,rp,_,px⟩ := decode cx
    obtain_dep ⟨s,t,fs,sd,st,_,ty⟩ := decode dy
    have ch := rel.compare p t x y px ty
    have i := cr_to_high_injective_l Z h.order h.generic ω η
    have eq := (low.equality r s c d fr fs rc sd).trans (ft_class_eq_l Z h.order h.generic (lift r) (lift s)).symm
    have mr := (low.membership r s c d fr fs rc sd).trans (ft_class_member_l Z h.order h.generic (lift r) (lift s)).symm
    rw [rp,st] at eq mr
    exact ⟨eq.trans ((⟨fun eq => i eq,congrArg (k)⟩ : (k) p = (k) t ↔ p = t).trans ch.1),
      mr.trans ((cr_to_high_member_l Z h.order h.generic ω η p t).trans ch.2)⟩
  obtain_dep ⟨F,fn,law⟩ := ZF.exists_setFunctionFromTo_of_denote zE E₀ φ σ (source := C'.val) (target := Y) (by
    intro c hc
    obtain_dep ⟨u,uc⟩ := (low.range c).mp hc
    obtain ⟨r,fr,rfl⟩ := (low.reps u).mp (low.function.bound_l uc).1
    obtain_dep ⟨p,ps,rp⟩ := source r fr
    obtain_dep ⟨x,px⟩ := (rel.left p).mp (subN p ps)
    exact ⟨x,code px r fr rp uc⟩) (fun _ _ _ _ hx hy => (compare hx hy).1.mp rfl) (by
      intro c x _ cx
      obtain_dep ⟨_,p,_,_,_,ps,px⟩ := decode cx
      exact (readY x).mpr ⟨p,ps,px⟩)
  have iso : Wc_iso_d C'.val S'.val Y F := by
    refine ⟨trY,fn0_of_function_l (ZF.modelsKP zE) fn,?_,?_,?_⟩
    · intro x hx
      obtain_dep ⟨p,ps,px⟩ := (readY x).mp hx
      obtain_dep ⟨r,fr,rp⟩ := represent ps
      obtain_dep ⟨c,cC,rc⟩ := low.function.2.1 (e r.graph) ((low.reps _).mpr ⟨r,fr,rfl⟩)
      exact ⟨c,cC,(law c x).mpr ⟨cC,code px r fr rp rc⟩⟩
    · intro a _ b _ x _ ax bx
      exact (compare ((law a x).mp ax).2 ((law b x).mp bx).2).1.mpr rfl
    · intro a _ b _ x _ y _ ax by₀
      exact (compare ((law a x).mp ax).2 ((law b y).mp by₀).2).2
  exact ⟨Y,(cr_collapse_transitive_l zE tr zV iso).1,readY⟩

include h in
/-- 低塔实际传递秩坍塌的每个值已属于同一个 P。
    每个源点分别选取严格低于 m 的地面秩界。 -/
theorem cr_rank_in_p_l (zE : E.Models ZF) (e : M.Domain → E.Domain)
    (ei : Function.Injective e) (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    (above : M.mem ω m) (reg : M.IsRegularCardinal I m) (strong : M.IsStrongLimitCardinal I m)
    {A q C S C₀ S₀ j D f V : E.Domain} (quot : Fe_quotient_d Z (G := G) e W A q C S)
    (lo : Wc_iso_d C₀ S₀ D f) (map : E.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP zE)) j C₀ C)
    {b : (N).Domain} (rel : Cr_rank_iso_d hZFC h e q j f D b) (ib : Cr_image_d hZFC h W b)
    (tr : E.TransitiveSet V) (fixed : E.MemberSubset (e W) V)
    {nv : Nonempty {x // E.mem x V}} (zV : (rt_model_l V nv).Models ZF)
    (trace : ∀ Q, M.mem Q W → ∃ H, E.mem H V ∧ ∀ x, E.mem x H ↔ ∃ p, M.mem p Q ∧ G p ∧ e p = x) :
    E.MemberSubset D V := by
  have image_tr {A : M.Domain} {b : (N).Domain} (im : Cr_image_d hZFC h A b)
      (tr : M.TransitiveSet A) : (N).TransitiveSet b := by
    let σ : Env M 1 := ⟨fun _ => A,fun _ => A⟩
    let τ : Env (N) 1 := ⟨fun _ => b,fun _ => b⟩
    let φ := Formula.isTransitive (.newest : Term 1)
    exact (Formula.satisfies_isTransitive_iff τ .newest).mp
      ((cr_ground_elementary_l hZFC h φ (Formula.isTransitive_freeClosed .newest rfl) σ τ (fun _ => im)).mp
        ((Formula.satisfies_isTransitive_iff σ .newest).mpr tr))
  intro x hx
  obtain_dep ⟨p,px⟩ := (rel.right x).mp hx
  obtain_dep ⟨_,r,_,rW,fn,eq⟩ := cr_rank_rep_l hZFC h above reg strong ib (fun _ h => h)
    ((rel.left p).mpr ⟨x,px⟩)
  obtain_dep ⟨β,B,βm,rank,sub⟩ := (ZF.v_unfold_l I Z h.rank r.graph).mp rW
  have trB := v_transitive_l I rank
  have fB : Fn0_d r.condition B r.graph := fn.retarget_l (fun {i y} iy => by
    obtain_dep ⟨d,pair,hd⟩ := iy
    obtain_dep ⟨u,v,_,hv,hdv⟩ := pair
    exact trB v (trB d (sub d hd) v ((hdv v).mpr (Or.inr rfl))) y ((hv y).mpr (Or.inr rfl)))
  obtain_dep ⟨b',ib'⟩ := cr_image_total_l hZFC h B
  obtain_dep ⟨t,it,mem⟩ := ft_representative_member_l Z h.order h.generic r (fn0_function_l (ZF.modelsKP Z) fB)
  have same := (ft_image_eq_l Z h.order h.generic (fun _ hq => ft_generic_point_l Z h.carrier h.generic hq) it ib').mpr rfl
  have pb' := (cr_to_high_member_l Z h.order h.generic ω η p b').mp (eq ▸ same ▸ mem)
  obtain_dep ⟨Y,yV,read⟩ := cr_bounded_collapse_l hZFC h zE e ei ef above reg strong quot lo map rel ib ib'
    (image_tr ib (v_transitive_l I h.rank)) (image_tr ib' trB) (ZF.v_mem_l I Z rank h.rank βm) tr fixed zV trace
  exact tr Y yV x ((read x).mpr ⟨p,pb',px⟩)

end YesMetaZFC.SetTheory.Stationary
