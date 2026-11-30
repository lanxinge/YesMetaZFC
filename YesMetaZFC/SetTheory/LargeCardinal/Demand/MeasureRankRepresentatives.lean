import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureThreadRank

/-! # 从坏线程树的有界秩到共同的下降代表列 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Rq_drop_at_d / rq_drop_at_m (n P θ f g v) in M :=
  ⟪∃ u, Fn0_d(n,P,u) ∧ u ⊆ v ∧ ∃ a ∈ θ, ∃ b ∈ θ,
    rd_entry0_sat_l(u,a,f) ∧ rd_entry0_sat_l(v,b,g) ∧ b ∈ a⟫

/-- 代表列是原模型中的一张实际图，每个后继测度集中于严格下降的词。 -/
structure Rq_desc_reps_d (ω P θ N S F : M.Domain) : Prop where
  function : Fn0_d ω S F
  words : ∀ n f, Rd_entry_d n f F → ∃ X, Rq_words_d n P X ∧ Fn0_d X θ f
  drop : ∀ n m f g, M.SuccessorOf m n → Rd_entry_d n f F → Rd_entry_d m g F →
    ∃ U B, Rd_entry_d m U N ∧ M.mem B U ∧ ∀ v, M.mem v B → Rq_drop_at_d n P θ f g v

private set_predicate Rq_rank_value_d / rq_rank_value_m (T R z v a) in M using Z.1 :=
  ⟪(v ∈ T ∧ rd_entry0_sat_l(v,a,R)) ∨ (v ∉ T ∧ Formula.satisfies_extensionalEq_iff_eq(a,z))⟫

private set_predicate Rq_rank_rep_d / rq_rank_rep_m (P θ T R z n f) in M using Z.1 :=
  ⟪∃ X, Rq_words_d(n,P,X) ∧ Fn0_d(X,θ,f) ∧
    ∀ v a, rd_entry0_sat_l(v,a,f) ↔ v ∈ X ∧ rq_rank_value_sat_l(T,R,z,v,a)⟫

/-- 在好前缀上取树秩，在其余词上补同一默认序数。每维的代表函数和整列
    都是通过原模型的实际分离、替换与选择取得的集合。 -/
theorem rq_rank_reps_l (CM : M.Models ZFC)
    {ω P H U_t N T θ α R z : M.Domain}
    (space : Fseq_space_d I ω P H) (tree : Tree_d H T)
    (tower : Rq_measure_tower_d ω P U_t N) (oθ : M.IsOrdinal θ) (αθ : M.mem α θ) (zθ : M.mem z θ)
    (rank : Cg_rank_d ω P T α R)
    (levels : ∀ n U X, Rd_entry_d n U N → Rq_words_d n P X →
      ∃ L, M.mem L U ∧ ∀ x, M.mem x L ↔ M.mem x X ∧ M.mem x T) :
    ∃ S F, Rq_desc_reps_d ω P θ N S F := by
  let kp := ZF.modelsKP Z
  let ρ : Env M 5 := ⟨fun i => [z,R,T,θ,P].get i,fun _ => z⟩
  let φ : BinarySchema 5 := {code := closedₛ rq_rank_rep_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  have sat n f : φ.denote ρ n f ↔ Rq_rank_rep_d P θ T R z n f :=
    readₛ rq_rank_rep_sat_l Z Z ..
  obtain ⟨S,F,fn,table⟩ := ZFC.collect_choice_l I CM φ ρ ω (fun n nw => by
    obtain ⟨X,words⟩ := ZF.exists_functionSpace Z I n P
    let ξ : Env M 3 := ⟨fun i => [z,R,T].get i,fun _ => z⟩
    let ψ : BinarySchema 3 := {code := closedₛ rq_rank_value_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
    have read v a : ψ.denote ξ v a ↔ Rq_rank_value_d T R z v a := readₛ rq_rank_value_sat_l Z ..
    obtain ⟨f,ff,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ ξ (source := X) (target := θ)
      (fun v hv => by
        classical
        by_cases ht : M.mem v T
        · obtain ⟨a,_,va⟩ := rank.function.2.1 v ht
          exact ⟨a,(read v a).mpr (.inl ⟨ht,va⟩)⟩
        · exact ⟨z,(read v z).mpr (.inr ⟨ht,rfl⟩)⟩)
      (fun v hv a b ha hb => by
        rcases (read v a).mp ha with ⟨ht,va⟩ | ⟨nt,eq⟩
        · rcases (read v b).mp hb with ⟨_,vb⟩ | ⟨no,_⟩
          · exact (fn0_function_l kp rank.function).1.2 v a b va vb
          · exact (no ht).elim
        · rcases (read v b).mp hb with ⟨ht,_⟩ | ⟨_,eq'⟩
          · exact (nt ht).elim
          · exact eq.trans eq'.symm)
      (fun v a hv ha => ((read v a).mp ha).elim
        (fun h => oθ.transitive α αθ a (rank.function.bound_l h.2).2)
        (fun h => h.2.symm ▸ zθ))
    exact ⟨f,(sat n f).mpr ⟨X,(rq_words_l Z).mpr words,fn0_of_function_l kp ff,
      fun v a => (graph v a).trans (and_congr_right fun _ => read v a)⟩⟩)
  have row {n f} (nf : Rd_entry_d n f F) := (sat n f).mp (table n f nf)
  refine ⟨S,F,fn0_of_function_l kp fn,fun n f nf => ?_,?_⟩
  · obtain ⟨X,xx,ff,_⟩ := row nf
    exact ⟨X,xx,ff⟩
  intro n m f g suc nf mg
  obtain ⟨X,xx,ff,rf⟩ := row nf
  obtain ⟨Y,yy,fg,rg⟩ := row mg
  have nw := fn.input_mem_of_pairMember nf
  have mw := fn.input_mem_of_pairMember mg
  obtain ⟨U,_,mU⟩ := tower.function.2.1 m mw
  obtain ⟨L,lU,law⟩ := levels m U Y mU yy
  refine ⟨U,L,mU,lU,fun v vl => ?_⟩
  obtain ⟨vy,vt⟩ := (law v).mp vl
  have fv := fn0_function_l kp ((yy v).mp vy)
  obtain ⟨u,cut⟩ := ZF.exists_restriction Z I v n
  have fu := cut.isSetFunctionFromTo fv (fun i hi => (suc i).mpr (.inl hi))
  have uv := (ds_restrict_iff_l I fu fv.1).mp cut
  have ut := tree.2 v vt u ((space u).mpr ⟨n,nw,fu⟩) uv
  have ux := (xx u).mpr (fn0_of_function_l kp fu)
  obtain ⟨a,_,ua⟩ := rank.function.2.1 u ut
  obtain ⟨b,_,vb⟩ := rank.function.2.1 v vt
  have ua' := (rf u a).mpr ⟨ux,.inl ⟨ut,ua⟩⟩
  have vb' := (rg v b).mpr ⟨vy,.inl ⟨vt,vb⟩⟩
  exact ⟨u,fn0_of_function_l kp fu,uv,a,(ff.bound_l ua').2,b,(fg.bound_l vb').2,ua',vb',
    rank.decrease u v a b ua vb ⟨n,nw,m,mw,fn0_of_function_l kp fu,fn0_of_function_l kp fv,suc,uv⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
