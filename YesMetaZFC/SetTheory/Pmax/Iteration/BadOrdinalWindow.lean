import YesMetaZFC.SetTheory.Pmax.Iteration.SuccessorHistoryWellFounded
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationOrdinalHistory

/-! # 将全长迭代的失败限制到根序数像以下 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

def Il_window_wf_d (b : M.Domain) : Prop :=
  WellFounded (fun a d : {y // M.mem y b} => M.mem a.val d.val)

/- 局部秩上的外部归纳只访问同一个有界窗口。传递性保证每个前驱仍可在原图上求秩。 -/
private theorem il_rank_acc_l {x A β F b : M.Domain}
    (rank : Il_rank_window_d x A β F) (inside : M.MemberSubset β b)
    (wf : Il_window_wf_d b) : Acc M.mem x := by
  obtain ⟨xa,tr,_,fn,down⟩ := rank
  have aux (q : {y // M.mem y b})
      (acc : Acc (fun a d : {y // M.mem y b} => M.mem a.val d.val) q) :
      ∀ y, M.mem y A → Rd_entry_d y q.val F → Acc M.mem y := by
    induction acc with
    | intro q _ ih =>
      intro y ya yq
      refine .intro y fun t ty => ?_
      have ta := tr y ya t ty
      obtain ⟨p,pβ,tp⟩ := fn.2.1 t ta
      let r : {y // M.mem y b} := ⟨p,inside p pβ⟩
      exact ih r (down t ta y ya p pβ q.val (fn.bound_l yq).2 ty tp yq) t ta tp
  obtain ⟨p,pβ,xp⟩ := fn.2.1 x xa
  exact aux ⟨p,inside p pβ⟩ (wf.apply ⟨p,inside p pβ⟩) x xa xp

variable (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 任一大行若外部不良基，已有某个原根序数的像，其严格成员关系不良基。 -/
theorem il_diagram_bad_window_l {ω α T Q G z κ J V c N R i f b C S : M.Domain}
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
  have map := d.elementary z i f c N R b C S zi zc ib src dst
  have hi := (d.order.bound z i (d.map_bound_l Z zi)).2
  have kpC := map.native_models_l Z hw src dst kp
  have cf := il_diagram_ordinal_cofinal_l Z hw hz d zc steps limits linear κN jN src kp i
  have rk := (il_local_rank_iff_l Z hw src dst map kp).mp rank
  apply Classical.byContradiction
  intro no
  apply bad
  refine ⟨fun x => ?_⟩
  obtain ⟨A,β,F,ρ⟩ := rk x
  have oβ := ρ.2.2.1
  have βr := (il_ord_native_l Z dst kpC β.property).mpr oβ
  obtain ⟨a,an,ar,b',ab,βb⟩ := cf hi f b C S zi ib dst β.val β.property βr
  let a₀ : (smdl_structure_l I (R := R) src.2.1).Domain := ⟨a,an⟩
  have oa := (il_ord_native_l Z src kp an).mp ar
  let b₀ : K.Domain := ⟨b',map.1.1.output_mem_of_pairMember ab⟩
  have ob : K.IsOrdinal b₀ := (il_ord_arrow_l Z hw src dst map kp ab).mp oa
  have wf : Il_window_wf_d b₀ := by
    apply Classical.byContradiction
    intro bad'
    exact no ⟨a₀,b',ab,oa,bad'⟩
  exact il_rank_acc_l ρ (ob.transitive.memberSubset (show K.mem β b₀ from βb)) wf

/-- 若序数成员关系不良基，则某个严格更小的初段已不良基。 -/
private theorem il_bad_shrink_l {b : M.Domain} (ob : M.IsOrdinal b) (bad : ¬ Il_window_wf_d b) :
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
theorem il_lifted_limit_bad_shrink_l {ω z κ J V c m D N R i f b C T η β : M.Domain} {v : Fin 8 → M.Domain}
    (hw : M.IsOmega ω) (hz : ∀ x, ¬ M.mem x z)
    (h : Il_lifted_d Z ω z κ J V c m D v)
    (linear : ∀ j k, M.mem k (v 0) → M.mem j k → Rd_entry_d j k (v 1))
    (src : Smdl_d I c N R) (kp : (smdl_structure_l I (R := R) src.2.1).Models KP)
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
  have mf := d.elementary z i f c N R b C T zi zc ib src dst
  let K := smdl_structure_l I (R := T) dst.2.1
  let β₀ : K.Domain := ⟨β,mf.1.1.output_mem_of_pairMember ee⟩
  have oβ : K.IsOrdinal β₀ := (il_ord_arrow_l Z hw src dst mf kp ee).mp oη
  obtain ⟨y,yβ,bad'⟩ := il_bad_shrink_l oβ bad
  have hi := (d.order.bound z i (d.map_bound_l Z zi)).2
  obtain ⟨k,ki,g,ζ,kg,zy⟩ := h.2.2.2.2 i b C T hi lim ib dst y.val y.property
  have kγ := d.order.ordinal.transitive i hi k ki
  obtain ⟨n,X,S,kn,pre⟩ := d.model_l Z kγ
  obtain ⟨q,zq⟩ := il_root_map_l Z d linear hz ((d.model_domain z).mpr ⟨c,zc⟩) kγ
  have mq := d.elementary z k q c N R n X S zq zc kn src pre
  have pg := d.elementary k i g n X S b C T kg kn ib pre dst
  obtain ⟨a,aX,ea⟩ := mq.1.1.2.2 η (mf.1.1.input_mem_of_pairMember ee)
  obtain ⟨a',_,ab⟩ := pg.1.1.2.2 a aX
  have eq := mf.1.1.1.2 η a' β (d.comp z k i q g f zq kg zi η a a' ea ab) ee
  have hβ : Rd_entry_d a β g := eq ▸ ab
  have low := (pg.relation_l I Z hw pre dst zy hβ).mpr yβ
  have oa := (il_ord_arrow_l Z hw src pre mq kp ea).mp oη
  have oz := oa.mem (show (smdl_structure_l I (R := S) pre.2.1).mem
    ⟨ζ,pg.1.1.input_mem_of_pairMember zy⟩ ⟨a,aX⟩ from low)
  have cert := (il_ord_native_l Z pre (mq.native_models_l Z hw src pre kp)
    (pg.1.1.input_mem_of_pairMember zy)).mpr oz
  exact ⟨k,n,X,S,q,g,a,ζ,y.val,ki,kn,pre,zq,kg,ea,low,cert,zy,yβ,y.property,bad'⟩

end YesMetaZFC.SetTheory.Pmax
