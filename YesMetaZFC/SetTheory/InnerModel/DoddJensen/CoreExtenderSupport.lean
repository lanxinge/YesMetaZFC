import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreExtenderWindow

/-! # 同时控制所有短鼠模型初段上的下降链

先在全部发生下降的层中取最小的鼠模型标记。这个标记的一个见证
支配其所在高度及以上的全部情形。其下只剩严格少于 δ 个高度。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ δ r P θ S A b c t u η R : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (wd : M.mem ω δ) (reg : M.IsRegularCardinal I δ)
  (fam : ∀ s, M.mem s P → Dj_mouse_code_d k ω s)
include hw wd reg fam

variable (p : M.Models KP) in
private set_predicate Dj_marked_d / dj_marked_m (ω κ r P δ A t) in M using p,p.1 :=
  ⟪∃ θ ∈ A, ∃ S, Dj_cut_d(ω,P,θ,t,S) ∧ Dj_local_desc_d(ω,κ,r,θ,S,δ)⟫

variable (p : M.Models KP) in
private set_predicate Dj_support_at_d / dj_support_at_m (ω κ r P δ θ b) in M using p,p.1 :=
  ⟪∀ S, Dj_front_d(ω,θ,S) → S ⊆ P →
    Dj_local_desc_d(ω,κ,r,θ,S,δ) → Dj_local_desc_d(ω,κ,r,θ,S,b)⟫

private theoremₛ dj_first_mark_l (ne : ∃ θ, M.mem θ A ∧ ∃ S,
    Dj_front_d k ω θ S ∧ M.MemberSubset S P ∧ Dj_local_desc_d k ω κ r θ S δ) :
    ∃ θ, M.mem θ A ∧ ∃ b, M.mem b δ ∧ ∀ η, M.mem η A →
      M.MemberSubset θ η → Dj_support_at_d k ω κ r P δ η b := by
  classical
  obtain_dep ⟨R,wo,read⟩ := dj_mouse_wellorder_l C hw fam
  obtainₛ L,cut := ⟪t ∈ P | Dj_marked_d(ω,κ,r,P,δ,A,t)⟫
  have least : ∃ t, Dj_marked_d k ω κ r P δ A t ∧ ∀ u,
      (M.mem u P ∨ u = P) → Dj_marked_d k ω κ r P δ A u → u = P ∨ t = u ∨ Rd_entry_d t u R := by
    by_cases some : ∃ t, M.mem t L
    · obtain_dep ⟨t,tl,low⟩ := wo.least L (fun u ul => ((cut u).mp ul).1) some
      refine ⟨t,((cut t).mp tl).2,fun u up good => ?_⟩
      rcases up with up | top
      · exact .inr ((low u ((cut u).mpr ⟨up,good⟩)).imp (Z.1.eq_of_same_members t u) id)
      · exact .inl top
    have top u (up : M.mem u P ∨ u = P) (good : Dj_marked_d k ω κ r P δ A u) :=
      up.resolve_left fun hu => some ⟨u,(cut u).mpr ⟨hu,good⟩⟩
    obtain_dep ⟨θ,ha,S,front,sub,bad⟩ := ne
    obtain_dep ⟨t,tp,marker⟩ := front.index_l C hw sub fam
    exact ⟨t,⟨θ,ha,S,marker,bad⟩,fun u up h => .inl (top u up h)⟩
  obtain_dep ⟨t,⟨θ,ha,S,marker,bad⟩,low⟩ := least
  obtain_dep ⟨b,bd,small⟩ := bad.support_l Z wd reg
  refine ⟨θ,ha,b,bd,fun η ea te T front sub fail => ?_⟩
  obtain_dep ⟨u,up,mark⟩ := front.index_l C hw sub fam
  exact small.mono_l te (marker.mono_l wo read mark te (low u up ⟨η,ea,T,mark,fail⟩)) (fun _ h => h)

private theoremₛ dj_single_mark_l (θ r κ : M.Domain) :
    ∃ b, M.mem b δ ∧ Dj_support_at_d k ω κ r P δ θ b := by
  classical
  by_cases ne : ∃ S, Dj_front_d k ω θ S ∧ M.MemberSubset S P ∧ Dj_local_desc_d k ω κ r θ S δ
  · obtainₛ A, pair := ⟪{θ,θ}⟫
    have ta := (pair θ).mpr (.inl rfl)
    obtain_dep ⟨η,ea,b,bd,low⟩ := dj_first_mark_l C hw wd reg fam ⟨θ,ta,ne⟩
    obtain rfl := ((pair η).mp ea).elim id id
    exact ⟨b,bd,low _ ta (fun _ h => h)⟩
  · exact ⟨ω,wd,fun S f sub h => (ne ⟨S,f,sub,h⟩).elim⟩

/-- 一张长扩张图上的所有局部非良基见证都能把坐标限制到同一个真初段。
只有坐标界发生改变，生成界和允许的鼠模型集合逐个保持。 -/
theoremₛ dj_support_bound_l (κ r : M.Domain) :
    ∃ b, M.mem b δ ∧ Dj_support_bound_d k ω κ r P δ b := by
  classical
  by_cases ne : ∃ θ, M.mem θ δ ∧ ∃ S,
      Dj_front_d k ω θ S ∧ M.MemberSubset S P ∧ Dj_local_desc_d k ω κ r θ S δ
  case neg => exact ⟨ω,wd,fun θ td S h sub fail => (ne ⟨θ,td,S,h,sub,fail⟩).elim⟩
  obtain_dep ⟨θ,td,b,bd,after⟩ := dj_first_mark_l C hw wd reg fam ne
  let φ : BinarySchema 5 := ⟨closedₛ dj_support_at_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 1) .newest⟩
  let ρ : Env M 5 := ⟨fun i => [ω,κ,r,P,δ].get i,fun _ => ω⟩
  have sat η a : φ.denote ρ η a ↔ Dj_support_at_d k ω κ r P δ η a :=
    readₛ dj_support_at_sat_l k ..
  obtain_dep ⟨f,fn,pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := θ) (Y := δ) (by
    intro η _
    obtain_dep ⟨a,ad,h⟩ := dj_single_mark_l C hw wd reg fam η r κ
    exact ⟨a,ad,(sat η a).mpr h⟩)
  obtain_dep ⟨c,cd,low⟩ := ZF.ord_range_bound_l I Z reg td
    (ZF.exists_inclusionInjection Z I (fun _ h => h)) fn
  have od := reg.isCardinal.1
  have up : ∃ d, M.mem d δ ∧ M.MemberSubset b d ∧ M.MemberSubset c d := by
    rcases od.compare_eq_l Z.1 bd cd with rfl | bc | cb
    · exact ⟨b,bd,fun _ h => h,fun _ h => h⟩
    · exact ⟨c,cd,(od.mem cd).transitive _ bc,fun _ h => h⟩
    · exact ⟨b,bd,fun _ h => h,(od.mem bd).transitive _ cb⟩
  obtain_dep ⟨d,dd,bsub,csub⟩ := up
  refine ⟨d,dd,fun η ed S front sp fail => ?_⟩
  rcases od.compare_eq_l Z.1 td ed with eq | te | et
  · exact (after η ed (eq ▸ fun _ h => h) S front sp fail).mono_l
      (fun _ h => h) (fun _ h => h) bsub
  · exact (after η ed ((od.mem ed).transitive θ te) S front sp fail).mono_l
      (fun _ h => h) (fun _ h => h) bsub
  · obtain_dep ⟨a,ac,ea⟩ := low.2.2 η et
    exact ((sat η a).mp (pick η a ea) S front sp fail).mono_l
      (fun _ h => h) (fun _ h => h) ((od.mem dd).transitive a (csub a ac))

end YesMetaZFC.SetTheory.InnerModel
