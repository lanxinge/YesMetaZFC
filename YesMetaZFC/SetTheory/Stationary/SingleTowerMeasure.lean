import YesMetaZFC.SetTheory.Stationary.SingleTowerFixed
import YesMetaZFC.Model.Forcing.Ground.SmallMeasureRepresentatives
import YesMetaZFC.Model.SetTheory.ProjectEmbedding
open scoped YesMetaZFC.Tactic.Slim

/-! # 低塔的常值像在高完备超滤上的迹

对一个地面代表逐坐标选择测度一侧。由完备性，存在同一个测度一集
同时读对全部坐标。用同一加强上的交迹，直接在原始塔商比较两个成员原子。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))


theoremₛ ct_pattern_l {D U β μ k A B f} (ultra : FilterZF.Maximal_d (ℳ := M) D U)
    (complete : Ed_complete_d β D U) (low : M.mem μ β)
    (size : M.IsSetInjectionFromTo I k A μ) (pow : M.IsPowerSetOf B D)
    (fn : M.IsSetFunctionFromTo I f A B) :
    ∃ C, M.mem C U ∧ ∀ x, M.mem x C → ∀ a y, Rd_entry_d a y f →
      (M.mem x y ↔ M.mem y U) := by
  classical
  obtainₛ (point) F, ff, read := ⟪a ∈ A ↦ T ∈ U |
    ∀ y, Rd_entry_d(a,y,f) → ∀ x, x ∈ T ↔ (x ∈ D ∧ (x ∈ y ↔ y ∈ U))⟫ using I
  case value =>
    intro a ha
    obtain ⟨y,hy,ay⟩ := fn.2.2 a ha
    have sub := (pow y).mp hy
    obtainₛ T, law := ⟪x ∈ D | x ∈ y ↔ y ∈ U⟫
    have tu : M.mem T U := by
      by_cases u : M.mem y U
      · exact ultra.1.2.2.1 y T u (fun x hx => (law x).mpr ⟨sub x hx,iff_of_true hx u⟩)
          (fun x hx => ((law x).mp hx).1)
      · have comp x : M.mem x T ↔ M.mem x D ∧ ¬ M.mem x y := by
          rw [law]
          simp only [u,iff_false]
        exact (FilterZF.maximal_decides_d (ZF.modelsKP Z) pow ultra sub comp).resolve_left u
    refine ⟨T,tu,fun b ab => ?_,fun t h => Z.1.eq_of_same_members _ _ fun x =>
      (law x).trans (h y ay x).symm⟩
    exact (fn.1.2 a y b ay ab) ▸ law
  obtain ⟨C,cu,inside⟩ := sm_inter_l Z ultra.1.2.1 complete low size ff
  refine ⟨C,cu,fun x hx a y ay => ?_⟩
  have ha := fn.input_mem_of_pairMember ay
  obtain ⟨T,_,aT⟩ := ff.2.2 a ha
  exact ((((read a T).mp aT).2 y ay x).mp (inside a ha T aT x hx)).2

variable {ω δ V P R : M.Domain} {G : M.Domain → Prop} (hw : M.IsOmega ω)
  (woodin : Woodin_d I δ) (rank : V_d I δ V)
  (carrier : Ct_carrier_d I ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d a b)
  (generic : Generic_d M P R P G)
local_alias "N" => ft_structure_l (ZFC.models_zf_l zC) order generic
local_alias "E" => extension_l M (ZFC.models_zf_l zC) P R P G
variable (e : M.Domain → (E).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (E).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ground : ∀ a, Gval_d M P R P G a (e a))
    (π : (N).Domain → (E).Domain) (pi : Function.Injective π)
    (pf : ∀ a y, (E).mem y (π a) ↔ ∃ b, (N).mem b a ∧ π b = y)
    (copies : ∀ p, Ct_copy_d zC order generic e p (π p))
variable {j : M.Domain → (N).Domain} (image : ∀ x, Ft_image_d Z order generic x (j x))

include hw woodin rank in
theoremₛ ct_level_size_l {A} (sub : M.MemberSubset A V) :
    ∃ k, M.IsSetInjectionFromTo I k A δ := by
  obtain ⟨w,_,ww,wd,reg,strong,_,_⟩ := id woodin
  obtain ⟨f,bij⟩ := ZFC.inaccessible_enumeration_l I zC hw (ww.eq_l Z.1 hw ▸ wd) reg strong rank
  obtainₛ g, inv, _ := ⟪invₛ(f)⟫
  obtain ⟨h,inj⟩ := ZF.exists_inclusionInjection Z I sub
  exact ZF.exists_compositionInjection Z I inj inv.1

include hw rank carrier image in
theoremₛ ct_embedding_l : Pe_d j :=
  fun φ cl ρ => (ft_project_elementary_l zC hw rank (Ct_carrier_d.refines_l I carrier)
    order generic φ cl ρ (image_env_l j ρ) (fun i => image (ρ.bound i))).symm

include hw woodin rank carrier image in
/-- 同一原测度一集上，所有常值点的成员判断与像超滤的成员判断一致。 -/
theoremₛ ct_measure_trace_l {D U β} (ultra : FilterZF.Maximal_d (ℳ := M) D U)
    (complete : Ed_complete_d β D U) (low : M.mem δ β)
    {a} (sub : (N).MemberSubset a (j D)) :
    ∃ C, M.mem C U ∧ ∀ x, M.mem x C → ((N).mem (j x) a ↔ (N).mem a (j U)) := by
  have elem : Pe_d j := ct_embedding_l zC hw rank carrier order generic image
  obtainₛ B, pow := ⟪𝒫(D)⟫
  have jp : (N).IsPowerSetOf (j B) (j D) := by
    transferₛ from pow via elem reading Formula.satisfies_isPowerSet_iff
  obtain ⟨r,eq,fn⟩ := ft_image_representative_l Z order generic (image B) ((jp a).mpr sub)
  subst a
  have rv := ((carrier r.condition).mp (generic.proper _ r.generic).1).1.1
  obtain ⟨k,size⟩ := ct_level_size_l zC hw woodin rank (v_transitive_l I rank _ rv)
  obtain ⟨C,cu,law⟩ := ct_pattern_l zC ultra complete low size pow fn
  refine ⟨C,cu,fun x hx => ?_⟩
  obtain ⟨s,sc,es⟩ := image x
  obtain ⟨t,tc,et⟩ := image U
  rw [← es,← et]
  change Ft_mem_d I s r ↔ Ft_mem_d I r t
  have step z y (ev : Ft_eval_d I r z y) : M.mem x y ↔ M.mem y U :=
    ev.elim fun w h => law x hx w y h.2
  constructor
  · rintro ⟨b,hb,bs,br,atB⟩
    obtain ⟨c,hc,cb,ct⟩ := ft_generic_common_l order generic hb t.generic
    refine ⟨c,hc,?_,ct,fun z hz => ?_⟩
    · exact ft_le_trans_l Z.1 cb br
    · obtain ⟨v,y,hv,hy,vy⟩ := atB.pull_l I Z.1 cb bs br z hz
      obtain rfl := s.eval_unique_l I Z.1 hv (sc.eval_l Z (ft_le_trans_l Z.1 cb bs) hz)
      exact ⟨y,U,hy,tc.eval_l Z ct hz,(step z y hy).mp vy⟩
  · rintro ⟨b,hb,br,bt,atB⟩
    obtain ⟨c,hc,cb,cs⟩ := ft_generic_common_l order generic hb s.generic
    refine ⟨c,hc,cs,?_,fun z hz => ?_⟩
    · exact ft_le_trans_l Z.1 cb br
    · obtain ⟨y,v,hy,hv,yv⟩ := atB.pull_l I Z.1 cb br bt z hz
      obtain rfl := t.eval_unique_l I Z.1 hv (tc.eval_l Z (ft_le_trans_l Z.1 cb bt) hz)
      exact ⟨x,y,sc.eval_l Z cs hz,hy,(step z y hy).mpr yv⟩

end YesMetaZFC.SetTheory.Stationary
