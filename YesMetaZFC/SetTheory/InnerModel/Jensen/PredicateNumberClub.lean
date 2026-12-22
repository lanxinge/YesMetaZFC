import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLevelSize
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalBound
import YesMetaZFC.SetTheory.Ideal.ClubIntersection
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! # 同时反射所有较小序数的编号

取不可数正则高度 θ。对于任意谓词及 κ < θ，在一条 club 上，
第 γ 层的序数高度恰为 γ，且它能把哪些 ξ < γ 单射到 κ 与顶层完全一致。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r s j u v w z ξ η : M.Domain}
variable {H R G t T : M.Domain}
open Ideal

set_predicate Ra_number_d / ra_number_m (κ X i) in M using (Extensional M) :=
  ⟪∃ f ∈ X, Co_inj0_d(i,κ,f)⟫

variable (l : M.Models KP) in
private set_predicate Ra_enough_d / ra_enough_m (κ A Y i b) in M using l,l.1 :=
  ⟪∃ X T, Ja_value_d(A,i,X) ∧ Ja_value_d(A,b,T) ∧ (∀ x ∈ X, KP.ord0_sat_l(x) → x ∈ b) ∧
    (Ra_number_d(κ,Y,i) → Ra_number_d(κ,T,i))⟫

variable (hw : M.IsOmega ω) (wt : M.mem ω θ) (reg : M.IsRegularCardinal I θ)
    (ly : Ja_value_d A θ Y)
include hw wt reg ly

private theoremₛ ja_enough_l (κ : M.Domain) (it : M.mem i θ) :
    ∃ b, M.mem b θ ∧ Ra_enough_d κ A Y i b := by
  have ot := reg.isCardinal.1
  obtain_dep ⟨X,lx⟩ := ja_value_exists_l K A i
  obtain_dep ⟨μ,mt,inf,im,_⟩ := ZF.common_cardinal_l I Z ot wt it it
  obtain_dep ⟨_,small⟩ := ja_cardinal_bound_l Z hw inf (ot.mem it) lx im
  obtain_dep ⟨d,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω (ot.mem it)
  have od := ZF.ordinalMultiplication_isOrdinal Z I (hw.isOrdinal k) (ot.mem it) mul
  have ht := ja_height_l Z hw (ot.mem it) mul lx
  have dt : M.mem d θ := by
    have no (sub : M.MemberSubset θ d) : False := by
      obtainₛ _,inc := ⟪θ ↪ X⟫ using I via fun x h => ((ht x).mp (sub x h)).1
      exact ZF.cardinal_not_le_member_l I Z reg.isCardinal mt (ZF.exists_compositionInjection Z I inc small)
    rcases KP.ordinal_trichotomy_l k od ot with eq | lt | gt
    · exact (no (eq ▸ fun _ h => h)).elim
    · exact lt
    · exact (no (od.transitive θ gt)).elim
  have choose : ∃ r, M.mem r θ ∧ ∃ R, Ja_value_d A r R ∧
      (Ra_number_d κ Y i → Ra_number_d κ R i) := by
    by_cases h : Ra_number_d κ Y i
    · obtain_dep ⟨f,fy,inj⟩ := h
      obtain_dep ⟨r,rt,R,lr,fr⟩ := (ja_limit_l K reg.isLimitOrdinal ly f).mp fy
      exact ⟨r,rt,R,lr,fun _ => ⟨f,fr,inj⟩⟩
    · exact ⟨i,it,X,lx,fun yes => (h yes).elim⟩
  obtain_dep ⟨r,rt,R,lr,inc⟩ := choose
  have both : ∃ b, M.mem b θ ∧ M.MemberSubset d b ∧ M.MemberSubset r b := by
    rcases ot.compare_eq_l Z.1 dt rt with eq | lt | gt
    · exact ⟨r,rt,eq ▸ fun _ h => h,fun _ h => h⟩
    · exact ⟨r,rt,(ot.mem rt).transitive d lt,fun _ h => h⟩
    · exact ⟨d,dt,fun _ h => h,od.transitive r gt⟩
  obtain_dep ⟨b,bt,db,rb⟩ := both
  obtain_dep ⟨T,lt⟩ := ja_value_exists_l K A b
  exact ⟨b,bt,X,T,lx,lt,fun x xx ox => db x ((ht x).mpr ⟨xx,ox⟩),
    fun h => (inc h).imp fun f a => ⟨ja_value_mono_l K rb lr lt f a.1,a.2⟩⟩


theoremₛ ja_number_club_l (kt : M.mem κ θ) :
    ∃ Γ, Oc_club_d θ Γ ∧ ∀ γ, M.mem γ Γ → M.mem κ γ ∧ M.IsLimitOrdinal γ ∧
      ∀ X, Ja_value_d A γ X → Ra_height_d γ X ∧
        ∀ i, M.mem i γ → (Ra_number_d κ X i ↔ Ra_number_d κ Y i) := by
  let φ : BinarySchema 3 := ⟨closedₛ ra_enough_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let e : Env M 3 := ⟨fun i => [κ,A,Y].get i,fun _ => Y⟩
  have sat i b : φ.denote e i b ↔ Ra_enough_d κ A Y i b := readₛ ra_enough_sat_l k ..
  have ot := reg.isCardinal.1
  obtain_dep ⟨F,fn,choice⟩ := zf_least_in_ordinal_l Z φ e (X := θ) ot (fun i it =>
    (ja_enough_l Z hw wt reg ly κ it).imp fun b a => ⟨a.1,(sat i b).mpr a.2⟩)
  obtain_dep ⟨D,club,closed⟩ := oc_fn_club_l I Z hw wt reg fn
  obtain_dep ⟨E,tail,above⟩ := oc_tail_club_l k reg.isLimitOrdinal kt
  obtain_dep ⟨Γ,cg,both⟩ := oc_inter_club_l I Z hw wt reg club tail
  refine ⟨Γ,cg,?_⟩
  intro γ hg
  obtain ⟨gd,ge⟩ := (both γ).mp hg
  obtain_dep ⟨gt,lim,close⟩ := (closed γ).mp gd
  refine ⟨((above γ).mp ge).2,lim,fun X lx => ?_⟩
  have pick i (ig : M.mem i γ) : ∃ b, M.mem b γ ∧ Ra_enough_d κ A Y i b := by
    obtain_dep ⟨b,_,ib⟩ := fn.2.1 i (ot.transitive γ gt i ig)
    exact ⟨b,close i b ig ib,(sat i b).mp (choice i b ib).2.2⟩
  refine ⟨fun x => ⟨fun xg => ⟨ja_value_ordinals_l K lim.1 lx x xg,lim.1.mem xg⟩,?_⟩,?_⟩
  · rintro ⟨xx,ox⟩
    obtain_dep ⟨i,ig,T,lt,xt⟩ := (ja_limit_l K lim lx x).mp xx
    obtain_dep ⟨b,bg,U,_,lu,_,bd,_⟩ := pick i ig
    obtain rfl := ja_value_unique_l K lt lu
    exact lim.1.transitive b bg x (bd x xt ox)
  · intro i ig
    obtain_dep ⟨b,bg,_,T,_,lt,_,read⟩ := pick i ig
    exact ⟨fun h => h.imp fun f a => ⟨ja_value_mono_l K (ot.transitive γ gt) lx ly f a.1,a.2⟩,
      fun h => (read h).imp fun f a => ⟨ja_value_mono_l K (lim.1.transitive b bg) lt lx f a.1,a.2⟩⟩

/-- 一个已经在顶层中出现的编号，在闭点处同时给出所有局部编号，
以及首个增加 κ 子集的宏后继。 -/
theoremₛ ja_first_power_club_l (kt : M.mem κ θ) :
    ∃ Γ, Oc_club_d θ Γ ∧ ∀ γ, M.mem γ Γ → Ra_number_d κ Y γ →
      M.mem κ γ ∧ M.IsLimitOrdinal γ ∧ ∃ X, Ja_value_d A γ X ∧ Ra_height_d γ X ∧
        Ra_local_size_d κ γ X ∧ ∃ c U W, M.mem c θ ∧ Ra_first_power_d A γ X κ c U W := by
  obtain_dep ⟨Γ,club,refl⟩ := ja_number_club_l Z hw wt reg ly kt
  refine ⟨Γ,club,?_⟩
  rintro γ hg ⟨f,fy,num⟩
  have gt := club.1.1 _ hg
  obtain ⟨kg,lim,exact'⟩ := refl _ hg
  obtain_dep ⟨X,lx⟩ := ja_value_exists_l K A γ
  obtain ⟨ht,eq⟩ := exact' X lx
  have gy := ja_value_ordinals_l K reg.isCardinal.1 ly γ gt
  have ky := ja_value_ordinals_l K reg.isCardinal.1 ly κ kt
  have inj := (co_inj0_iff_l k).mp num
  refine ⟨kg,lim,X,lx,ht,?_,?_⟩
  · intro i ig
    apply (eq i ig).mpr
    have iy := ja_value_trans_l K ly γ gy i ig
    obtain_dep ⟨g,hy,r⟩ := ja_restrict_injection_l Z reg.isCardinal.1 ly fy iy ky inj (lim.1.transitive i ig)
    exact ⟨g,hy,(co_inj0_iff_l k).mpr r⟩
  · obtain_dep ⟨r,ry,fn,onto,_⟩ := ja_retract_l Z reg.isCardinal.1 ly ky gy lim.2.1 fy inj
    exact ja_first_collapse_l Z hw lim.1 lx lim ht kg reg.isCardinal.1 ly gt ry fn onto

end YesMetaZFC.SetTheory.InnerModel
