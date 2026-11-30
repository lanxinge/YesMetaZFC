import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureTowerDescent

/-! # 全部实际维数上的序数值商表 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Rq_ordinal_spec_d / rq_ordinal_spec_m (X θ U G δ q) in M using Z.1 :=
  ⟪Rq_words_d(X,θ,G) ∧ Formula.satisfies_isOrdinal_iff(δ) ∧ Fn0_d(G,δ,q) ∧
    (∀ a ∈ δ, ∃ f ∈ G, rd_entry0_sat_l(f,a,q)) ∧
    ∀ f g a b, rd_entry0_sat_l(f,a,q) → rd_entry0_sat_l(g,b,q) →
      (Formula.satisfies_extensionalEq_iff_eq(a,b) ↔ rp_eq_sat_l(θ,U,f,g)) ∧
      (a ∈ b ↔ ∃ A ∈ U, ∀ x ∈ A, Rq_point_d(θ,f,g,x))⟫

theorem rq_ordinal_spec_l {X θ U G δ q : M.Domain} :
    Rq_ordinal_spec_d X θ U G δ q ↔ Rq_ordinal_quotient_d Z X θ U G δ q := by
  let kp := ZF.modelsKP Z
  exact ⟨fun ⟨space,o,ff,onto,read⟩ => ⟨(rq_words_l Z).mp space,o,fn0_function_l kp ff,onto,read⟩,
    fun h => ⟨(rq_words_l Z).mpr h.space,h.ordinal,fn0_of_function_l kp h.function,h.onto,h.read⟩⟩

set_predicate Rq_tower_row_d / rq_tower_row_m (P θ N n c) in M using Z, Z.1 :=
  ⟪∃ U X G δ q, rd_entry0_sat_l(n,U,N) ∧ Rd_quad_d(c,X,G,δ,q) ∧
    Rq_words_d(n,P,X) ∧ rq_ordinal_spec_sat_l(X,θ,U,G,δ,q)⟫

structure Rq_tower_quotients_d (ω P θ N C J : M.Domain) : Prop where
  function : Fn0_d ω C J
  row : ∀ n c, Rd_entry_d n c J → Rq_tower_row_d P θ N n c

include Z in
/-- 按实际维数同时收集规范序数商。每行的原测度由同一塔图读出。 -/
theorem rq_tower_quotients_l (CM : M.Models ZFC) {ω P θ U_t N : M.Domain}
    (hw : M.IsOmega ω) (oθ : M.IsOrdinal θ) (ne : ∃ z, M.mem z θ)
    (tower : Rq_measure_tower_d ω P U_t N) :
    ∃ C J, Rq_tower_quotients_d ω P θ N C J := by
  let kp := ZF.modelsKP Z
  let ρ : Env M 3 := ⟨fun i => [N,θ,P].get i,fun _ => ω⟩
  let φ : BinarySchema 3 := {code := closedₛ rq_tower_row_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat n c : φ.denote ρ n c ↔ Rq_tower_row_d P θ N n c := readₛ rq_tower_row_sat_l Z ..
  obtain ⟨C,J,fn,graph⟩ := ZFC.collect_choice_l I CM φ ρ ω fun n nw => by
    obtain ⟨U,_,nU⟩ := tower.function.2.1 n nw
    obtain ⟨X,xx,u,cc⟩ := tower.measures n U nU
    obtain ⟨G,δ,q,h⟩ := rq_ordinal_quotient_l Z hw (ZFC.dc_l I CM hw) oθ ne u cc
    obtain ⟨c,code⟩ := rd_quad_exists_l kp X G δ q
    exact ⟨c,(sat n c).mpr ⟨U,X,G,δ,q,nU,code,xx,(rq_ordinal_spec_l Z).mpr h⟩⟩
  exact ⟨C,J,fn0_of_function_l kp fn,fun n c h => (sat n c).mp (graph n c h)⟩

include Z in
/-- 表中的词域由维数唯一决定，故可直接读取该商所用测度的实际滤子性质。 -/
theorem Rq_measure_tower_d.filter_l {ω P U_t N n U X : M.Domain}
    (tower : Rq_measure_tower_d ω P U_t N) (nU : Rd_entry_d n U N)
    (xx : Rq_words_d n P X) : FilterZF.Maximal_d (ℳ := M) X U := by
  obtain ⟨Y,yy,u,_⟩ := tower.measures n U nU
  exact Z.1.eq_of_same_members Y X (fun t => (yy t).trans (xx t).symm) ▸ u

end YesMetaZFC.SetTheory.LargeCardinal
