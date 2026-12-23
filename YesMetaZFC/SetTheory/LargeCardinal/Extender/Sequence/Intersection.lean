import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedFamily
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedCoherence

/-! # 通过低层的隶属关系验证短交封闭性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω e R S j d γ f P i a A V n h D F p β μ m E B : M.Domain}
variable {L Q s T U W N A' ρ D₀ K C : M.Domain}

/-- 对每个短指标 i，只记录该行中属于它的测试点。 -/
private set_predicate Eg_section_d / eg_section_m (R i A) in M :=
  ⟪∀ s ∈ A, rd_entry0_sat_l(s,i,R)⟫

private theoremₛ eg_section_delta_l {n} (R i A : Term n) : (eg_section_m R i A).IsDelta0 :=
  .forallMem _ (rd_entry0_delta_l ..)

private set_predicate Eg_meet_d / eg_meet_m (R μ D B) in M :=
  ⟪∀ s ∈ D, s ∈ B ↔ ∀ i ∈ μ, rd_entry0_sat_l(s,i,R)⟫

private theoremₛ eg_meet_delta_l {n} (R μ D B : Term n) : (eg_meet_m R μ D B).IsDelta0 :=
  .forallMem _ (.iff (.mem ..) (.forallMem _ (rd_entry0_delta_l ..)))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 指标集和底集在低层中时，整族集合的隶属关系也在低层中。
这里不需要把超滤 U 或整列 f 放进低层。 -/
private theoremₛ eg_relation_l (ob : M.IsOrdinal β) (lv : InnerModel.Ja_value_d P β V)
    (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d P γ N) (agree : Ra_agree_d d V N)
    (mv : M.mem μ V) (dv : M.mem D V) (un : M.mem U N) (fn : M.mem f N)
    (ff : Fn0_d μ U f) (bound : ∀ A, M.mem A U → M.MemberSubset A D) :
    ∃ R, M.mem R V ∧ ∀ i A, Rd_entry_d i A f → ∀ s, M.mem s A ↔ Rd_entry_d s i R := by
  have cv := (ja_value_closed_l K ob lv).1
  have cn := (ja_value_closed_l K og ln).1
  haveₛ⟨T,tv,prod⟩ := ja_prod_l k cv dv mv
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ set! (p D m U f) ⟪∃ s ∈ D, ∃ i ∈ m, ⌜kpair0_m⌝ₚ(p,s,i) ∧
      ∃ A ∈ U, ⌜rd_entry0_m⌝ₚ(i,A,f) ∧ s ∈ A⟫
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..))))) }
  let ρ := envₛ[D,μ,U,f]
  have sat p : φ.toUnarySchema.denote ρ p ↔ ∃ s, M.mem s D ∧ ∃ i, M.mem i μ ∧
      KPair_d M p s i ∧ ∃ A, M.mem A U ∧ Rd_entry_d i A f ∧ M.mem s A := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,rd_entry0_sat_l Z.1,Formula.satisfies_mem_iff]
    rfl
  haveₛ⟨R,rn,cut⟩ := ja_separation_l Z og ln (agree.sub _ tv) φ ρ
    (by rowₛ [agree.sub _ dv,agree.sub _ mv])
  refine ⟨R,agree.subset_l k cv cn tv rn (fun p h => ((cut _).mp h).1),fun i A ia s => ?_⟩
  haveₛ⟨im,au⟩ := ff.bound_l ia
  constructor
  · intro sa
    have sd := bound _ au _ sa
    haveₛ⟨p,tag⟩ := I.total s i
    exact ⟨p,tag,(cut _).mpr ⟨(prod _).mpr ⟨s,sd,i,im,tag⟩,
      (sat _).mpr ⟨s,sd,i,im,tag,A,au,ia,sa⟩⟩⟩
  rintro ⟨p,tag,pr⟩
  haveₛ⟨_,_,_,_,key,B,_,ib,sb⟩ := (sat p).mp ((cut _).mp pr).2
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag key
  exact (fn0_function_l k ff).1.2 _ _ _ ib ia ▸ sb

/-- 供体所见的每个长度小于 d 的测度一集族，其交仍命中原支撑。
沿索引图送出隶属关系以后，每个指标都被固定。 -/
theoremₛ Es_family_d.short_meet_l (hw : M.IsOmega ω)
    (ob : M.IsOrdinal β) (lv : InnerModel.Ja_value_d P β V)
    (og : M.IsOrdinal γ) (ln : InnerModel.Ja_value_d P γ N) (agree : Ra_agree_d d V N)
    (map : Ra_delta_map_d k V W j) (crit : Wd_crit_d I V j d e)
    (sub : M.MemberSubset L e) (fam : Es_family_d I j d L S F)
    (nw : M.mem n ω) (fa : Fn0_d n L a) (au : Rd_entry_d a U F)
    (sp : Ep_space_d d n D) (un : M.mem U N)
    (md : M.mem μ d) (fn : M.mem f N) (ff : Fn0_d μ U f) :
    ∃ B, M.mem B U ∧ ∀ s, M.mem s B ↔ M.mem s D ∧ Ed_all_d μ U f s := by
  have filter := fam.filter_l Z sp fa au
  have low := ja_generated_source_l Z hw ob lv agree.index
  haveₛ⟨D₀,E,dv,space,de,high⟩ := low.spaces_l Z hw map crit.image nw
  obtain rfl := Z.1.eq_of_same_members D D₀ fun s => (sp s).trans (space s).symm
  have mv := low.transitive _ agree.index _ md
  haveₛ⟨R,rv,read⟩ := eg_relation_l Z ob lv og ln agree mv dv un fn ff
    (fun A h => ((filter A).mp h).1)
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ set! (s m R) ⟪∀ i ∈ m, ⌜rd_entry0_m⌝ₚ(s,i,R)⟫
    delta0 := deltaₛ .forallMem _ (rd_entry0_delta_l ..) }
  let ρ := envₛ[μ,R]
  have sat s : φ.toUnarySchema.denote ρ s ↔ ∀ i, M.mem i μ → Rd_entry_d s i R := by
    simp only [φ,schema_eval,Formula.satisfies_forallMem_iff,rd_entry0_sat_l Z.1]
    rfl
  haveₛ⟨B,bv,cut⟩ := ja_separation_l Z ob lv dv φ ρ (by rowₛ)
  have law : Eg_meet_d R μ D B := fun s sd =>
    (cut s).trans ((and_iff_right sd).trans (sat s))
  haveₛ⟨Q,_,rq⟩ := map.inject.1.2.2 _ rv
  haveₛ⟨C,_,bc⟩ := map.inject.1.2.2 _ bv
  have image : Eg_meet_d Q μ E C := by
    transferₛ from law via map.delta using [rq,crit.fixed _ md,de,bc,eg_meet_delta_l] reading eg_meet_sat_l
  refine ⟨B,(filter B).mpr ⟨fun s h => ((cut s).mp h).1,C,bc,
    (image a ((high a).mpr (fa.mono_target_l sub))).mpr ?_⟩,fun s => (cut _).trans
      (and_congr Iff.rfl ((sat _).trans ?_))⟩
  · intro i im
    haveₛ⟨A,aw,ia⟩ := ff.2.1 _ im
    haveₛ⟨_,A',aa,yes⟩ := (filter A).mp aw
    have old : Eg_section_d R i A := fun s => (read _ _ ia s).mp
    have new : Eg_section_d Q i A' := by
      transferₛ from old via map.delta using [rq,crit.fixed _ (crit.ordinal.transitive _ md _ im),
        aa,eg_section_delta_l] reading eg_section_sat_l
    exact new _ yes
  refine ⟨fun all i im A _ ia => (read _ _ ia s).mpr (all i im),fun all i im => ?_⟩
  haveₛ⟨A,aw,ia⟩ := ff.2.1 _ im
  exact (read _ _ ia s).mp (all i im A aw ia)

end YesMetaZFC.SetTheory.LargeCardinal
