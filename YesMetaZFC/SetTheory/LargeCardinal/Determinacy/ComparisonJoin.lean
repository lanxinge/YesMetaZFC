import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.ComparisonGame
import YesMetaZFC.Model.SetTheory.Images.DecoderTransfer
open scoped YesMetaZFC.Tactic.Slim

/-! # 将两个通过逐坐标检验的实数集合并成一个

交替写入 x 和 y，以两者的成员性相同为收益。固定一个实参数后，
相应截面或其补集恢复另一个集合。这个编码也适用于空集和整个实数域。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable {ω B X Y W P η : M.Domain}

noncomputable def Tc_join_d (Z : M.Models ZF) (B X Y W : M.Domain) : Prop :=
  M.MemberSubset X B ∧ M.MemberSubset Y B ∧
  ∃ L R, M.mem L B ∧ M.mem R B ∧ ∀ x y, M.mem x B → M.mem y B →
    ((M.mem x X ↔ M.mem y Y) ↔ ∃ w, M.mem w W ∧ Re_d (kp_pair_l (ZF.modelsKP Z)) L w x ∧
      Re_d (kp_pair_l (ZF.modelsKP Z)) R w y)

theoremₛ Tc_join_d.symm_l (h : Tc_join_d Z B X Y W) : Tc_join_d Z B Y X W := by
  obtain ⟨sx,sy,L,R,lb,rb,read⟩ := h
  refine ⟨sy,sx,R,L,rb,lb,fun y x hy hx => ?_⟩
  exact iff_comm.trans ((read x y hx hy).trans (exists_congr fun w => and_congr_right fun _ => and_comm))

theoremₛ tc_join_l (s : Nat → M.Domain) (onto : Function.Surjective s) (base : Baire_d I ω B)
    (x : Tc_each_d I ω η B X) (y : Tc_each_d I ω η B Y) :
    ∃ W, Tc_each_d I ω η B W ∧ Tc_join_d Z B X Y W := by
  let k := ZF.modelsKP Z
  obtain ⟨F,E,V,L,R,g⟩ := alt_base_l Z base
  have both {u v} (hu : M.mem u B) (hv : M.mem v B) :
      ∃ w, M.mem w B ∧ Re_d I L w u ∧ Re_d I R w v := by
    obtain ⟨σ,fs,first⟩ := alt_write_l Z (b := true) (J := V) base.1 g.space g.clock.first ((base.2 _).mp hu)
      (fun n i ni => (g.turns _).mpr ⟨g.clock.first.1.output_mem_of_pairMember ni,g.clock.even_l Z base.1 n i ni⟩)
    obtain ⟨τ,ft,second⟩ := alt_write_l Z (b := false) (J := V) base.1 g.space g.clock.second ((base.2 _).mp hv)
      (fun n i ni h => g.clock.odd_l Z base.1 n i ni ((g.turns _).mp h).2)
    obtain ⟨w,fw,sw,tw⟩ := cg_battle_l Z (J := V) base.1 g.space fs ft
    exact ⟨w,(base.2 _).mpr fw,first _ fw sw,second _ fw tw⟩
  obtainₛ W,read := ⟪w ∈ B | ∃ u ∈ B, ∃ v ∈ B,
    Re_d(L,w,u) ∧ Re_d(R,w,v) ∧ (u ∈ X ↔ v ∈ Y)⟫ using I
  have agree {w u v} (wb : M.mem w B) (hu : M.mem u B) (hv : M.mem v B)
      (l : Re_d I L w u) (r : Re_d I R w v) : M.mem w W ↔ (M.mem u X ↔ M.mem v Y) := by
    refine ⟨?_,fun h => (read _).mpr ⟨wb,u,hu,v,hv,l,r,h⟩⟩
    intro h
    obtain ⟨_,_,_,_,_,l',r',eq⟩ := (read _).mp h
    exact re_unique_l I Z.1 l' l ▸ re_unique_l I Z.1 r' r ▸ eq
  refine ⟨W,⟨fun _ h => ((read _).mp h).1,?_⟩,x.1,y.1,L,R,(base.2 _).mpr g.clock.first.1,
    (base.2 _).mpr g.clock.second.1,?_⟩
  · intro i δ row
    obtain ⟨A,ta,a⟩ := (x.2 _ _ row).slice_l CM base s onto g.space g.clock.first.1
    obtain ⟨D,td,d⟩ := (y.2 _ _ row).slice_l CM base s onto g.space g.clock.second.1
    apply ta.iff_l CM base s onto td
    intro w
    constructor
    · intro h
      obtain ⟨wb,_,_,_,_,l,r,c⟩ := (read _).mp h
      exact ⟨wb,(a _ _ wb l).trans (c.trans (d _ _ wb r).symm)⟩
    · rintro ⟨wb,cmp⟩
      obtain ⟨u,fu,l⟩ := re_exists_l I Z g.clock.first.1 ((base.2 _).mp wb)
      obtain ⟨v,fv,r⟩ := re_exists_l I Z g.clock.second.1 ((base.2 _).mp wb)
      exact (agree wb ((base.2 _).mpr fu) ((base.2 _).mpr fv) l r).mpr
        ((a _ _ wb l).symm.trans (cmp.trans (d _ _ wb r)))
  · intro u v hu hv
    obtain ⟨w,wb,l,r⟩ := both hu hv
    exact ⟨fun h => ⟨w,(agree wb hu hv l r).mpr h,l,r⟩,
      fun ⟨_,h,l₀,r₀⟩ => (agree ((read _).mp h).1 hu hv l₀ r₀).mp h⟩

variable (J₀ : kpair_convention_l.Interpretation M) (side : Bool) in
private set_predicate Tc_slice_d / tc_slice_m (L R W y x) in M using J₀ :=
  ⟪if side then (∃ w ∈ W, Re_d(L,w,x) ∧ Re_d(R,w,y)) else
      ¬ ∃ w ∈ W, Re_d(L,w,x) ∧ Re_d(R,w,y)⟫

theoremₛ Tc_join_d.recover_l (base : Baire_d I ω B) (join : Tc_join_d Z B X Y W)
    (tr : M.TransitiveSet P) (hb : La_d P B) (hw : La_d P W) : La_d P X := by
  let k := ZF.models_kpi_l Z
  let D := la_model_l P k
  let z := la_model_zf_l P Z tr
  let J := kp_pair_l (ZF.modelsKP z)
  let e : D.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have ef := la_full_l P k tr
  let b : D.Domain := ⟨B,hb⟩
  let u : D.Domain := ⟨W,hw⟩
  obtain ⟨sub,_,L,R,lb,rb,read⟩ := join
  obtain ⟨y,yb⟩ := lar_baire_ne_l Z base
  let l : D.Domain := ⟨L,la_transitive_l P k tr hb lb⟩
  let r : D.Domain := ⟨R,la_transitive_l P k tr hb rb⟩
  let t : D.Domain := ⟨y,la_transitive_l P k tr hb yb⟩
  obtain ⟨side,sign⟩ : ∃ s : Bool, (s = true ↔ M.mem y Y) :=
    (Classical.em (M.mem y Y)).elim (fun h => ⟨true,iff_of_true rfl h⟩)
      (fun h => ⟨false,iff_of_false Bool.false_ne_true h⟩)
  obtainₛ A,cut := ⟪x ∈ b | Tc_slice_d[side] (l,r,u,t,x)⟫ using J
  have law (x : D.Domain) (xb : M.mem x.val B) : Tc_slice_d I side L R W y x.val ↔ M.mem x.val X := by
    have cmp := read _ _ xb yb
    cases side
    · change (¬ ∃ w, M.mem w W ∧ Re_d I L w x.val ∧ Re_d I R w y) ↔ _
      rw [← cmp,iff_false_intro (mt sign.mpr Bool.false_ne_true),iff_false]
      exact Classical.not_not
    · change (∃ w, M.mem w W ∧ Re_d I L w x.val ∧ Re_d I R w y) ↔ _
      rw [← cmp,iff_true_intro (sign.mp rfl),iff_true]
  have pull (x : D.Domain) : Tc_slice_d I side L R W y x.val ↔
      (if side then ∃ w, D.mem w u ∧ Re_d J l w x ∧ Re_d J r w t
       else ¬ ∃ w, D.mem w u ∧ Re_d J l w x ∧ Re_d J r w t) := by
    have yes : (∃ w, M.mem w W ∧ Re_d I L w x.val ∧ Re_d I R w y) ↔
        ∃ w, D.mem w u ∧ Re_d J l w x ∧ Re_d J r w t := by
      constructor
      · rintro ⟨w,wu,lw,rw⟩
        obtain ⟨v,vu,rfl⟩ := (ef u w).mp wu
        exact ⟨v,vu,(re_image_iff_l z Z e ei ef).mpr lw,(re_image_iff_l z Z e ei ef).mpr rw⟩
      · rintro ⟨w,wu,lw,rw⟩
        exact ⟨w.val,wu,(re_image_iff_l z Z e ei ef).mp lw,(re_image_iff_l z Z e ei ef).mp rw⟩
    cases side
    · exact not_congr yes
    · exact yes
  have eq : A.val = X := by
    apply Z.1.eq_of_same_members
    intro x
    constructor
    · intro h
      obtain ⟨x',ha,rfl⟩ := (ef A x).mp h
      obtain ⟨xb,yes⟩ := (cut _).mp ha
      exact (law x' xb).mp ((pull _).mpr yes)
    · intro hx
      obtain ⟨x',xb,rfl⟩ := (ef b x).mp (sub _ hx)
      exact (cut x').mpr ⟨xb,(pull _).mp ((law x' xb).mpr hx)⟩
  exact eq ▸ A.property

end YesMetaZFC.SetTheory.LargeCardinal
