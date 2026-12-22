import YesMetaZFC.SetTheory.Pmax.Iteration.SuccessorHistoryWellFounded
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationOrdinalHistory
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationCutHistory
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationArchiveWindow

section _merged_0_BadOrdinalWindow
/-! # 将全长迭代的失败限制到根序数像以下 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

noncomputable def Il_window_wf_d (b : M.Domain) : Prop :=
  WellFounded (fun a d : {y // M.mem y b} => M.mem a.val d.val)

/- 局部秩上的外部归纳只访问同一个有界窗口。传递性保证每个前驱仍可在原图上求秩。 -/
private theoremₛ il_rank_acc_l {x A β F b}
    (rank : Il_rank_window_d x A β F) (inside : M.MemberSubset β b)
    (wf : Il_window_wf_d b) : Acc M.mem x := by
  obtain_dep ⟨xa,tr,_,fn,down⟩ := rank
  have aux (q : {y // M.mem y b})
      (acc : Acc (fun a d : {y // M.mem y b} => M.mem a.val d.val) q) :
      ∀ y, M.mem y A → Rd_entry_d y q.val F → Acc M.mem y := by
    induction acc with
    | intro q _ ih =>
      intro y ya yq
      refine .intro y fun t ty => ?_
      have ta := tr y ya t ty
      chaseₛ [fn] at t as ⟨p,pβ,tp⟩
      let r : {y // M.mem y b} := ⟨p,inside p pβ⟩
      exact ih r (down t ta y ya p pβ q.val (fn.bound_l yq).2 ty tp yq) t ta tp
  chaseₛ [fn] at x as ⟨p,pβ,xp⟩
  balance [aux, (wf.apply ⟨p,inside p pβ⟩)]

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 任一大行若外部不良基，已有某个原根序数的像，其严格成员关系不良基。 -/
theoremₛ il_diagram_bad_window_l {ω α T Q G z κ J V c N R i f b C S}
    (hw : M.IsOmega ω) (hz : ∀ x, ¬ M.mem x z)
    (d : It_diagram_d I ω α T Q G) (zc : Rd_entry_d z c Q)
    (steps : Il_input_successors_d Z ω α Q G z κ J V) (limits : Il_input_limits_d Z α Q G)
    (linear : ∀ j k, M.mem k α → M.mem j k → Rd_entry_d j k T) (κN : M.mem κ N) (jN : M.mem J N)
    (src : Smdl_d I c N R) (kp : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (rank : Il_local_rank_d (M := smdl_structure_l I (R := R) src.2.1))
    (zi : It_map_d G z i f) (ib : Rd_entry_d i b Q) (dst : Smdl_d I b C S) :
    let K := smdl_structure_l I (R := S) dst.2.1
    let map := d.elementary z i f c N R b C S zi zc ib src dst
    ¬ WellFounded K.mem →
      ∃ a : (smdl_structure_l I (R := R) src.2.1).Domain, ∃ b', ∃ ab : Rd_entry_d a.val b' f,
        (smdl_structure_l I (R := R) src.2.1).IsOrdinal a ∧
        ¬ Il_window_wf_d (M := K) ⟨b',map.1.1.output_mem_of_pairMember ab⟩ := by
  classical
  dsimp only
  intro bad
  let K := smdl_structure_l I (R := S) dst.2.1
  haveₛ map := d.elementary via []
  have hi := (d.order.bound z i (d.map_bound_l Z zi)).2
  haveₛ kpC := map.native_models_l via []
  haveₛ cf := il_diagram_ordinal_cofinal_l via [i]
  have rk := (fillₛ il_local_rank_iff_l via []).mp rank
  apply Classical.byContradiction
  intro no
  apply bad
  refine ⟨fun x => ?_⟩
  obtain_dep ⟨A,β,F,ρ⟩ := rk x
  have oβ := ρ.2.2.1
  have βr := (il_ord_native_l Z dst kpC β.property).mpr oβ
  obtain_dep ⟨a,an,ar,b',ab,βb⟩ := cf hi f b C S zi ib dst β.val β.property βr
  let a₀ : (smdl_structure_l I (R := R) src.2.1).Domain := ⟨a,an⟩
  have oa := (il_ord_native_l Z src kp an).mp ar
  let b₀ : K.Domain := ⟨b',by chaseₛ⟩
  have ob : K.IsOrdinal b₀ := by balance [Iff.mp, il_ord_arrow_l]
  have wf : Il_window_wf_d b₀ := by
    apply Classical.byContradiction
    intro bad'
    exact no ⟨a₀,b',ab,oa,bad'⟩
  exact il_rank_acc_l ρ (ob.transitive.memberSubset (show K.mem β b₀ from βb)) wf

/-- 若序数成员关系不良基，则某个严格更小的初段已不良基。 -/
private theoremₛ il_bad_shrink_l {b} (ob : M.IsOrdinal b) (bad : ¬ Il_window_wf_d b) :
    ∃ x, M.mem x b ∧ ¬ Il_window_wf_d x := by
  classical
  apply Classical.byContradiction
  intro no
  apply bad
  refine ⟨fun x => .intro x (fun y yx => ?_)⟩
  have wx : Il_window_wf_d x.val := Classical.byContradiction (fun h => no ⟨x.val,x.property,h⟩)
  let inc (u : {y // M.mem y x.val}) : {y // M.mem y b} := ⟨u.val,ob.transitive x.val x.property u.val u.property⟩
  have ox := ob.mem x.property
  have move (u : {y // M.mem y x.val}) (acc : Acc (fun a d : {y // M.mem y x.val} => M.mem a.val d.val) u) :
      Acc (fun a d : {y // M.mem y b} => M.mem a.val d.val) (inc u) := by
    induction acc with
    | intro v _ ih =>
      refine .intro (inc v) (fun t tv => ?_)
      let r : {y // M.mem y x.val} := ⟨t.val,ox.transitive v.val v.property t.val tv⟩
      have eq : inc r = t := Subtype.ext rfl
      exact eq ▸ ih r tv
  let y₀ : {t // M.mem t x.val} := ⟨y.val,yx⟩
  have eq : inc y₀ = y := Subtype.ext rfl
  exact eq ▸ move y₀ (wx.apply y₀)

/-- 在极限的大行中，把坏窗口缩到来自某个较早阶段的序数。
    该序数严格低于根参数在较早阶段的像，原极限腿将其送入仍然不良基的窗口。 -/
theoremₛ il_lifted_limit_bad_shrink_l {ω z κ J V c m D N R i f b C T η β : M.Domain} {v : Fin 8 → M.Domain}
    (hw hz)
    (h : Il_lifted_d Z ω z κ J V c m D v)
    (linear : ∀ j k, M.mem k (v 0) → M.mem j k → Rd_entry_d j k (v 1))
    (src kp)
    (lim : M.IsLimitOrdinal i) (zi : It_map_d (v 5) z i f) (ib : Rd_entry_d i b (v 4))
    (dst : Smdl_d I b C T) (ee : Rd_entry_d η β f) :
    let K := smdl_structure_l I (R := T) dst.2.1
    let mf := h.1.elementary z i f c N R b C T zi h.2.2.1.1 ib src dst
    (smdl_structure_l I (R := R) src.2.1).IsOrdinal ⟨η,mf.1.1.input_mem_of_pairMember ee⟩ →
    ¬ Il_window_wf_d (M := K) ⟨β,mf.1.1.output_mem_of_pairMember ee⟩ →
      ∃ k n X S q g a ζ y, M.mem k i ∧ Rd_entry_d k n (v 4) ∧ Smdl_d I n X S ∧
        It_map_d (v 5) z k q ∧ It_map_d (v 5) k i g ∧
        Rd_entry_d η a q ∧ Rd_entry_d ζ a S ∧ Rr_truth_d I X S (KP.ord0_m .newest) (fun _ : Fin 1 => ζ) ∧
        Rd_entry_d ζ y g ∧ Rd_entry_d y β T ∧
        ∃ hy : M.mem y C, ¬ Il_window_wf_d (M := K) ⟨y,hy⟩ := by
  dsimp only
  intro oη bad
  let d := h.1
  have zc := h.2.2.1.1
  haveₛ mf := d.elementary .. zi zc ib src dst
  let K := smdl_structure_l I (R := T) dst.2.1
  let β₀ : K.Domain := ⟨β,by chaseₛ⟩
  have oβ : K.IsOrdinal β₀ := by balance [Iff.mp, il_ord_arrow_l]
  obtain_dep ⟨y,yβ,bad'⟩ := il_bad_shrink_l oβ bad
  have hi := (d.order.bound z i (d.map_bound_l Z zi)).2
  obtain_dep ⟨k,ki,g,ζ,kg,zy⟩ := h.2.2.2.2 i b C T hi lim ib dst y.val y.property
  have kγ := d.order.ordinal.transitive i hi k ki
  obtain_dep ⟨n,X,S,kn,pre⟩ := d.model_l Z kγ
  obtain_dep ⟨q,zq⟩ := il_root_map_l Z d linear hz ((d.model_domain z).mpr ⟨c,zc⟩) kγ
  haveₛ mq := d.elementary via [zc]
  haveₛ pg := d.elementary via [ib]
  chaseₛ [mq.1] at η as ⟨a,aX,ea⟩
  chaseₛ [pg.1] at a as ⟨a',_,ab⟩
  have eq := mf.1.1.1.2 η a' β (d.comp z k i q g f zq kg zi η a a' ea ab) ee
  have hβ : Rd_entry_d a β g := eq ▸ ab
  have low := (pg.relation_l I Z hw pre dst zy hβ).mpr yβ
  have oa := (il_ord_arrow_l Z hw src pre mq kp ea).mp oη
  have oz := oa.mem (show (smdl_structure_l I (R := S) pre.2.1).mem
    ⟨ζ,by chaseₛ⟩ ⟨a,aX⟩ from low)
  have cert := (il_ord_native_l Z pre (fillₛ mq.native_models_l via [])
    (by chaseₛ)).mpr oz
  exact_pack ⟨k,n,X,S,q,g,a,ζ,y.val,ki,kn,pre,zq,kg,ea,low,cert,zy,yβ,y.property,bad'⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_BadOrdinalWindow

section _merged_1_RelationCutBadWindow
/-! # 将大行的坏窗口保留在实际遗传根初段 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 若根截面包含坏窗口的原参数，则原大史在该行截断后给出同长度的小坏史。
    下降关系反射到同一个窗口，所有后继继续用原大泛型。 -/
theoremₛ il_diagram_cut_bad_window_l {ω α T Q G z κ J H c B R d D S m P η i b C W p a β}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (diag : It_diagram_d I ω α T Q G) (zc : Rd_entry_d z c Q)
    (filters : Il_input_successors_d Z ω α Q G z κ J H) (cover : Il_input_limits_d Z α Q G)
    (linear : ∀ k j, M.mem j α → M.mem k j → Rd_entry_d k j T) (hz : ∀ x, ¬ M.mem x z)
    (base : Ssub_d I c d B R D S) (cut : ∀ x, M.mem x D ↔ Rd_entry_d x m R) (hm : M.mem m B)
    (kD : M.mem κ D) (pD : M.mem P D) (jD : M.mem J D) (ηD : M.mem η D)
    (kpD : (smdl_structure_l I (R := S) base.target.2.1).Models KP)
    (kpB : (smdl_structure_l I (R := R) base.source.2.1).Models KP)
    (budget : Il_budget_d (M := smdl_structure_l I (R := R) base.source.2.1)
      ⟨κ,base.subset κ kD⟩ ⟨m,hm⟩ ⟨P,base.subset P pD⟩)
    (ideal : Id_ideal_d (M := smdl_structure_l I (R := R) base.source.2.1) ⟨κ,base.subset κ kD⟩ ⟨J,base.subset J jD⟩)
    (thD : Sc_theory_d I ω D S) (thB : Sc_theory_d I ω B R)
    (uD : Sc_uniform_d I ω D S κ) (uB : Sc_uniform_d I ω B R κ)
    (endβ : M.SuccessorOf β i) (ib : Rd_entry_d i b Q) (dst : Smdl_d I b C W)
    (zp : It_map_d G z i p) (ηa : Rd_entry_d η a p)
    (bad : ¬ WellFounded (fun x y : {x // M.mem x C ∧ Rd_entry_d x a W} => Rd_entry_d x.val y.val W)) :
    Il_bad_window_d Z ω β z κ J i η d := by
  have hi := (diag.model_domain i).mpr ⟨b,ib⟩
  have βord := KP.successor_isOrdinal kp (diag.order.ordinal.mem hi) endβ
  have inside : M.MemberSubset β α := fun j hj => ((endβ j).mp hj).elim
    (diag.order.ordinal.transitive i hi j) (fun eq => (Z.1.eq_of_same_members j i eq).symm ▸ hi)
  have hzβ : M.mem z β := (diag.order.forward z i (diag.map_bound_l Z zp)).elim
    (fun eq => eq.symm ▸ endβ.predecessor_mem) (fun h => (endβ z).mpr (.inl h))
  obtain_dep ⟨U,uo,us,ur⟩ := il_order_prefix_l Z diag.order βord inside
  obtain_dep ⟨Q₀,G₀,pre,_,_,qs,gs⟩ := il_diagram_prefix_l Z diag inside uo us ur
  have lin k j hj hk := (ur k j).mpr ⟨linear k j (inside j hj) hk,hj⟩
  have zc' := (qs z c).mpr ⟨hzβ,zc⟩
  have ib' := (qs i b).mpr ⟨endβ.predecessor_mem,ib⟩
  have zp' := (gs z i p).mpr ⟨endβ.predecessor_mem,zp⟩
  have steps : Il_input_successors_d Z ω β Q₀ G₀ z κ J H := by
    refine ⟨filters.1,fun j k hj jk => ?_⟩
    obtain_dep ⟨u,ju,h⟩ := filters.2 j k (inside j hj) jk
    exact ⟨u,ju,fun q ζ J' n X T e Y V f zq kζ jJ kn mx je my kf => h q ζ J' n X T e Y V f
      ((gs z k q).mp zq).2 kζ jJ ((qs k n).mp kn).2 mx ((qs j e).mp je).2 my ((gs k j f).mp kf).2⟩
  have limits : Il_input_limits_d Z β Q₀ G₀ := by
    intro j e Y V hj lj je my y hy
    obtain_dep ⟨k,kj,f,x,kf,xy⟩ := cover j e Y V (inside j hj) lj ((qs j e).mp je).2 my y hy
    exact_pack ⟨k,kj,f,x,(gs k j f).mpr ⟨hj,kf⟩,xy⟩
  obtain_dep ⟨A,K,rows,small,first,ss,sc,graph⟩ := fillₛ il_cut_history_l via [budget, steps]
  obtain_dep ⟨e,ie⟩ := (rows.domain i).mp endβ.predecessor_mem
  obtain_dep ⟨l,zl⟩ := small.map_l Z (pre.map_bound_l Z zp')
  haveₛ mp := pre.elementary via [base.source]
  chaseₛ [mp.1] at m as ⟨m',m'C,mm⟩
  obtain_dep ⟨E,V,sub,subcut⟩ := fillₛ rows.read .. ib' dst zp' mm ie
  have ηl := (graph z i p l d D S zp' zl first base.target η a).mpr ⟨ηD,ηa⟩
  have al : M.mem a E := (fillₛ small.elementary .. zl first ie base.target sub.target).1.1.output_mem_of_pairMember ηl
  have ex : Rf_ext_d I B R := fun x hx y hy h => congrArg Subtype.val
    (kpB.1.eq_of_same_members ⟨x,hx⟩ ⟨y,hy⟩ (fun z => h z.val z.property))
  chaseₛ [mp.1, (base.subset κ kD)] at κ as ⟨κ',_,kk⟩
  chaseₛ [mp.1, (base.subset P pD)] at P as ⟨P',_,pp⟩
  have trans := (il_native_budget_image_l Z hw base.source dst ex mp ⟨κ,base.subset κ kD⟩ ⟨m,hm⟩
    ⟨P,base.subset P pD⟩ kk mm pp budget).1
  have below (x : M.Domain) (hx : M.mem x C) (xa : Rd_entry_d x a W) : M.mem x E :=
    (subcut x).mpr (trans ⟨a,sub.subset a al⟩ ((subcut a).mp al) ⟨x,hx⟩ xa)
  have bad' : ¬ WellFounded (fun x y : {x // M.mem x E ∧ Rd_entry_d x a V} => Rd_entry_d x.val y.val V) := by
    intro good
    let f (x : {x // M.mem x C ∧ Rd_entry_d x a W}) : {x // M.mem x E ∧ Rd_entry_d x a V} := by
      haveₛ hx := below .. x.property.1 x.property.2
      exact ⟨x.val,hx,(sub.relation x.val a).mpr ⟨hx,al,x.property.2⟩⟩
    apply bad
    exact Subrelation.wf (fun {x y} xy => (sub.relation x.val y.val).mpr
      ⟨(f x).property.1,(f y).property.1,xy⟩) (InvImage.wf f good)
  obtain_dep ⟨s,ds⟩ := il_external_window_descent_l Z hw dc wf bad'
  exact_pack ⟨U,A,K,H,e,E,V,l,a,s,small,lin,hzβ,hz,first,ss,sc,endβ,zl,ie,sub.target,ηl,ds⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_RelationCutBadWindow
