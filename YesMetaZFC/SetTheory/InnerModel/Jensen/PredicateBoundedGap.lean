import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSubsetHull
import YesMetaZFC.SetTheory.Ord.DefinableMinimum

/-! # 首次出现新的有界子集或二元关系

同时对 η 以下所有指标最小化。首次变化必在宏后继，前一步的每个有界
子集和关系都已在 Jη 中。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {ω η δ κ a b R L X Y T x i Q : M.Domain}

set_predicate Ra_bounded_d / ra_bounded_m (i x) in M :=
  ⟪x ⊆ i ∨ ∀ p ∈ x, ∃ u ∈ i, ∃ v ∈ i, kpair0_sat_l(p,u,v)⟫

theoremₛ ra_bounded_iff_l (sq : ∀ p, M.mem p Q ↔
    ∃ a, M.mem a i ∧ ∃ b, M.mem b i ∧ KPair_d M p a b) :
    Ra_bounded_d i x ↔ M.MemberSubset x i ∨ M.MemberSubset x Q :=
  or_congr Iff.rfl ⟨fun h p hp => (sq p).mpr (h p hp),fun h p hp => (sq p).mp (h p hp)⟩

theoremₛ Ra_bounded_d.mono_l (h : Ra_bounded_d i x) (sub : M.MemberSubset i b) :
    Ra_bounded_d b x := by
  rcases h with low | rel
  · exact .inl fun z zx => sub z (low z zx)
  · refine .inr fun p px => ?_
    obtain_dep ⟨u,ui,v,vi,tag⟩ := rel p px
    exact ⟨u,sub _ ui,v,sub _ vi,tag⟩

private set_predicate Ra_new_code_d / ra_new_code_m (R η L b) in M :=
  ⟪∃ Y, Ja_value_d(R,b,Y) ∧ ∃ i ∈ η, ∃ x ∈ Y, Ra_bounded_d(i,x) ∧ x ∉ L⟫

structure Ra_first_gap_d (R η L a X Y : M.Domain) : Prop where
  ordinal : M.IsOrdinal a
  above : M.MemberSubset η a
  level : Ja_value_d R a X
  step : Ja_step_d R X Y
  old : ∀ ⦃i x⦄, M.mem i η → M.mem x X → Ra_bounded_d i x → M.mem x L
  new : ∃ i, M.mem i η ∧ ∃ x, M.mem x Y ∧ Ra_bounded_d i x ∧ ¬ M.mem x L

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ ra_first_gap_l (oe : M.IsOrdinal η) (lim : M.IsLimitOrdinal δ)
    (le : Ja_value_d R η L) (ld : Ja_value_d R δ T) (ie : M.mem i η)
    (xt : M.mem x T) (bound : Ra_bounded_d i x) (miss : ¬ M.mem x L) :
    ∃ a X Y, M.mem a δ ∧ Ra_first_gap_d R η L a X Y := by
  let φ : UnarySchema 3 := ⟨closedₛ ra_new_code_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨Fin.cases R (Fin.cases η (fun _ => L)),fun _ => R⟩
  have sat b : φ.denote ρ b ↔ Ra_new_code_d R η L b := readₛ ra_new_code_sat_l Z.1 ..
  obtain_dep ⟨c,cd,U,lu,xu⟩ := (ja_limit_l K lim ld x).mp xt
  obtain_dep ⟨b,ob,first,min⟩ := ZF.ordinal_min_l Z φ ρ (lim.1.mem cd)
    ((sat c).mpr ⟨U,lu,i,ie,x,xu,bound,miss⟩)
  have bd : M.mem b δ := by
    rcases KP.ordinal_trichotomy_l k ob (lim.1.mem cd) with eq | lt | gt
    · exact eq.symm ▸ cd
    · exact lim.1.transitive c cd b lt
    · exact (min c gt ((sat c).mpr ⟨U,lu,i,ie,x,xu,bound,miss⟩)).elim
  obtain_dep ⟨Y,ly,u,ue,z,zy,low,out⟩ := (sat b).mp first
  rcases ob.classify Z.1 with zero | ⟨a,oa,s⟩ | lb
  · exact (ja_zero_l K zero ly z zy).elim
  · obtain_dep ⟨X,lx⟩ := ja_value_exists_l K R a
    have ab := s.predecessor_mem
    have ea : M.MemberSubset η a := by
      rcases KP.ordinal_trichotomy_l k oe oa with eq | lt | gt
      · exact eq ▸ fun _ h => h
      · exact oa.transitive η lt
      have be : M.MemberSubset b η := fun t tb => ((s t).mp tb).elim (oe.transitive a gt t)
        (fun same => (Z.1.eq_of_same_members t a same).symm ▸ gt)
      exact (out (ja_value_mono_l K be ly le z zy)).elim
    refine ⟨a,X,Y,lim.1.transitive b bd a ab,oa,ea,lx,ja_successor_l K oa s lx ly,?_,u,ue,z,zy,low,out⟩
    intro v y ve yx hy
    exact Classical.byContradiction fun no => min a ab ((sat a).mpr ⟨X,lx,v,ve,y,yx,hy,no⟩)
  · obtain_dep ⟨a,ab,X,lx,zx⟩ := (ja_limit_l K lb ly z).mp zy
    exact (min a ab ((sat a).mpr ⟨X,lx,u,ue,z,zx,low,out⟩)).elim

/-- 在任意旧码库 L 外首度出现的小码。不要求 L 本身为 J[R] 层，亦不要求末层是极限层。 -/
theoremₛ ra_first_gap_through_l {σ N} (oe : M.IsOrdinal σ) (cap : M.MemberSubset η σ) (od : M.IsOrdinal δ)
    (le : Ja_value_d R σ N)
    (old : ∀ ⦃u z⦄, M.mem u η → M.mem z N → Ra_bounded_d u z → M.mem z L)
    (ld : Ja_value_d R δ T) (ie : M.mem i η)
    (xt : M.mem x T) (bound : Ra_bounded_d i x) (miss : ¬ M.mem x L) :
    ∃ a X Y, M.mem a δ ∧ M.MemberSubset σ a ∧ Ra_first_gap_d R η L a X Y := by
  let φ : UnarySchema 3 := ⟨closedₛ ra_new_code_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨Fin.cases R (Fin.cases η (fun _ => L)),fun _ => R⟩
  have sat b : φ.denote ρ b ↔ Ra_new_code_d R η L b := readₛ ra_new_code_sat_l Z.1 ..
  have final := (sat δ).mpr ⟨T,ld,i,ie,x,xt,bound,miss⟩
  obtain_dep ⟨b,ob,first,min⟩ := ZF.ordinal_min_l Z φ ρ od final
  have bd : M.MemberSubset b δ := by
    rcases KP.ordinal_trichotomy_l k ob od with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact od.transitive b lt
    · exact (min δ gt final).elim
  obtain_dep ⟨Y,ly,u,ue,z,zy,low,out⟩ := (sat b).mp first
  rcases ob.classify Z.1 with zero | ⟨a,oa,s⟩ | lb
  · exact (ja_zero_l K zero ly z zy).elim
  · obtain_dep ⟨X,lx⟩ := ja_value_exists_l K R a
    have ab := s.predecessor_mem
    have ea : M.MemberSubset σ a := by
      rcases KP.ordinal_trichotomy_l k oe oa with eq | lt | gt
      · exact eq ▸ fun _ h => h
      · exact oa.transitive σ lt
      have be : M.MemberSubset b σ := fun t tb => ((s t).mp tb).elim (oe.transitive a gt t)
        (fun same => (Z.1.eq_of_same_members t a same).symm ▸ gt)
      exact (out (old ue (ja_value_mono_l K be ly le z zy) low)).elim
    refine ⟨a,X,Y,bd a ab,ea,oa,(fun i hi => ea i (cap i hi)),lx,ja_successor_l K oa s lx ly,?_,u,ue,z,zy,low,out⟩
    intro v y ve yx hy
    exact Classical.byContradiction fun no => min a ab ((sat a).mpr ⟨X,lx,v,ve,y,yx,hy,no⟩)
  · obtain_dep ⟨a,ab,X,lx,zx⟩ := (ja_limit_l K lb ly z).mp zy
    exact (min a ab ((sat a).mpr ⟨X,lx,u,ue,z,zx,low,out⟩)).elim

/-- 新关系连同它的指标界生成整个后继层。否则第一核会在前驱层里
重新给出这份关系。 -/
theoremₛ ja_new_generated_l (hw : M.IsOmega ω) (ok : M.IsOrdinal κ)
    (pred : ∀ x, M.mem x R → M.MemberSubset x κ ∨
      ∃ i, M.mem i κ ∧ ∃ l, M.mem l κ ∧ KPair_d M x i l)
    (oa : M.IsOrdinal a) (lx : Ja_value_d R a X) (step : Ja_step_d R X Y)
    (ky : M.mem κ Y) (xy : M.mem x Y) (low : Ra_bounded_d κ x) (new : ¬ M.mem x X) :
    ∃ s, M.SuccessorOf s κ ∧ Ra_generated_d k ω R Y s x := by
  obtain_dep ⟨b,ob,ab⟩ := KP.ordinal_successor_l k oa
  obtain_dep ⟨W,lw⟩ := ja_value_exists_l K R b
  obtain rfl := ja_step_unique_l K step (ja_successor_l K oa ab lx lw)
  obtainₛ Q,sq := ⟪κ ×ₖ κ⟫
  obtain_dep ⟨d,D,od,db,ld,_,xd,s,ks,gen,_⟩ := ja_subset_core_l Z hw ok pred ob lw ky xy
    (((ra_bounded_iff_l sq).mp low).imp_right fun h => ⟨Q,sq,h⟩)
  have ad : M.mem a d := by
    rcases KP.ordinal_trichotomy_l k od oa with eq | lt | gt
    · exact (new (ja_value_unique_l K (eq ▸ ld) lx ▸ xd)).elim
    · exact (new (ja_value_mono_l K (oa.transitive d lt) ld lx x xd)).elim
    · exact gt
  have same := Z.1.eq_of_same_members d b fun i => Iff.intro (db i) (fun ib =>
    ((ab i).mp ib).elim (od.transitive a ad i) (fun e => (Z.1.eq_of_same_members i a e).symm ▸ ad))
  subst d
  obtain rfl := ja_value_unique_l K lw ld
  exact ⟨s,ks,gen⟩

/-- 指标可以增大到 η 以下的任意共同界，因而可以同时容纳谓词的支撑。 -/
theoremₛ Ra_first_gap_d.generated_l {u} (hw) (oe) (iu : M.MemberSubset i u)
    (ue : M.mem u η) (rel : M.IsSetRelationOn (kp_pair_l k) R i) (gap : Ra_first_gap_d R η L a X Y)
    (xy) (low : Ra_bounded_d u x) (new : ¬ M.mem x L) :
    ∃ s, M.SuccessorOf s u ∧ Ra_generated_d k ω R Y s x := by
  have pred p (pr : M.mem p R) : M.MemberSubset p u ∨
      ∃ a, M.mem a u ∧ ∃ b, M.mem b u ∧ KPair_d M p a b := by
    obtain_dep ⟨a,b,tag⟩ := rel.1 p pr
    obtain ⟨ai,bi⟩ := rel.2 a b ⟨p,tag,pr⟩
    exact .inr ⟨a,iu a ai,b,iu b bi,tag⟩
  have ux := ja_value_ordinals_l K gap.ordinal gap.level u (gap.above u ue)
  exact ja_new_generated_l Z hw (oe.mem ue) pred gap.ordinal gap.level gap.step
    ((ja_step_spec_l K gap.step).2.1 u ux) xy low (fun xx => new (gap.old ue xx low))

end YesMetaZFC.SetTheory.InnerModel
