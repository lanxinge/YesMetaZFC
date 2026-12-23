import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMissingPairEarlier

/-! # 最早缺失对决定所有坚实缺表候选的高部
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R P i a b r A n t h D p α B Q T ρ b₀ θ K : M.Domain}
variable {a₀ : M.Domain}

/-- P 是 Q 中不低于 r 的部分。 -/
set_predicate Rmp_high_d / rmp_high_m (r Q P) in M :=
  ⟪∀ i, i ∈ P ↔ i ∈ Q ∧ i ∉ r⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω)
include Z hw

theoremₛ Rmp_first_d.unique_l (ot : M.IsOrdinal θ)
    (a₀ : Rmp_first_d k ω θ D h P a) (b₀ : Rmp_first_d k ω θ D h Q b) :
    P = Q ∧ a = b := by
  haveₛ⟨_,_,_,_,same⟩ := rmp_least_l Z hw ot a₀.1 a₀.2.1
  haveₛ⟨rfl,rfl⟩ := same _ _ a₀
  exact same _ _ b₀

variable (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (ht : Ra_height_d θ X)
    (hs : Spred_d I c X B R) (wx : M.mem ω X) (lev : Rth_level_d k ω c X θ n D ρ)
include oa lx ht hs wx lev

/-- 若在 r 处已有一份坚实的缺表参数 P，最早缺失对可在读完 P 后
继续添写 r 以下的坐标，但不能提前在某个高位处分歧。 -/
theoremₛ Rmp_first_d.prefix_l (first : Rmp_first_d k ω θ D h Q b)
    (ok : Rmp_valid_d k ω θ P r) (solid : Rp_solid_d D P h)
    (miss : ¬ Rp_data_d D r P h) :
    Rmp_high_d r Q P ∧ M.MemberSubset b r := by
  have ot := (ht.nonempty_limit_l Z oa lx wx).1
  haveₛ⟨_,_,_,lt,same⟩ := rmp_least_l Z hw ot ok miss
  rw [(same _ _ first).1,(same _ _ first).2] at lt
  have part : M.MemberSubset P Q ∧ (∀ i, M.mem i Q → ¬ M.mem i P → M.mem i r) ∧
      M.MemberSubset b r := by
    rcases lt with ⟨rfl,rfl⟩ | high | ⟨pq,br,low⟩
    · exact ⟨fun _ h => h,fun _ h no => (no h).elim,fun _ h => h⟩
    · exact (first.2.1 (solid.earlier_l Z hw oa lx ht hs wx lev ok.1.1.1 ok.1.1.2.1
        first.1.1.1.1 first.1.1.1.2.1 first.1.1.2.1 high)).elim
    exact ⟨pq,low,ok.1.2.1.transitive _ br⟩
  exact ⟨fun i =>
    ⟨fun ip => ⟨part.1 i ip,fun ir => KP.mem_irrefl_d k i (ok.1.1.2.2 _ ip _ ir)⟩,
      fun t => Classical.byContradiction fun no => t.2 (part.2.1 i t.1 no)⟩,part.2.2⟩

omit hs in
/-- 任意缺失对的末界都不低于本行投射。 -/
theoremₛ Rmp_first_d.lower_l (hx : M.mem h X) (first : Rmp_first_d k ω θ D h Q b) :
    M.MemberSubset ρ b := by
  have ot := (ht.nonempty_limit_l Z oa lx wx).1
  have cl := (ja_value_closed_l K oa lx).1
  have qx := rd_finite_mem_l Z hw cl wx first.1.1.1.1
    (fun _ t => ((ht _).mp (first.1.1.1.2.1 _ t)).1)
  rcases KP.ordinal_trichotomy_l k (lev.unfold_l.2.1.ordinal_l ot) first.1.1.2.1 with eq | lt | gt
  · exact eq ▸ fun _ h => h
  · exact first.1.1.2.1.transitive _ lt
  haveₛ⟨p,px,key⟩ := cl.pair_l k qx hx
  haveₛ⟨T,_,hit⟩ := lev.unfold_l.2.1.2 _ gt _ px
  exact (first.2.1 ⟨p,T,key,hit⟩).elim

end YesMetaZFC.SetTheory.InnerModel
