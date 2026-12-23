import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradePromotion

/-! # 高次关系的带参否定
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R i a A n t h D v α m E B G ρ σ τ θ K : M.Domain}


variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl
variable {l : Nat} {Φ : (Fin l → M.Domain) → Prop}

/-- 正负判定的一次升阶。打包的哑参数使零元语句也能使用同一个读表过程。 -/
theoremₛ Rg_def_d.neg_l (sx : M.MemberSubset σ X) (wx : M.mem ω X)
    (next : Rth_next_d k ω c X θ D σ G) (full : Rth_full_d X G ω)
    (wt : M.mem ω τ) (test : Rg_def_d hs D σ Φ) : Rg_def_d hs G τ (fun v => ¬ Φ v) := by
  haveₛ⟨E,graph,read⟩ := test.pack_l Z hw oa lx hs sx wx
  have question := graph.verdict_l Z hw oa lx hs cl sx next full wx wt false
  exact rg_unpack_l Z oa lx hs wx (Ψ := fun t => ¬ M.mem t E) question
    (fun _ inside _ tx tag => not_congr (read _ inside _ tx tag))

/-- 只要目标行号严格较大，就能在该行询问下面任意一个关系的否定。
先抬到目标的前驱，只在最后用一次否定。 -/
theoremₛ Rg_def_d.neg_above_l (ot : M.IsOrdinal θ) (tx : M.MemberSubset θ X)
    (lev : Rth_level_d k ω c X θ n D σ) (high : Rth_above_d k ω c X θ ω n)
    (ws : M.mem ω σ) (below : Rth_level_d k ω c X θ m G τ) (mn : M.mem m n)
    (test : Rg_def_d hs G τ Φ) : Rg_def_d hs D σ (fun v => ¬ Φ v) := by
  rcases lev.unfold_l.2.2 with ⟨zero,_⟩ | ⟨i,in',E,ρ,succ,prior,next⟩
  · exact (zero _ mn).elim
  have oi := hw.members_areOrdinals k i prior.unfold_l.1
  have mi : M.MemberSubset m i := ((succ m).mp mn).elim (oi.transitive _)
    (fun e => Z.1.eq_of_same_members m i e ▸ fun _ h => h)
  have wr := high _ in' _ _ prior
  have earlier : Rth_above_d k ω c X θ ω i := fun a ai =>
    high a ((succ _).mpr (.inl ai))
  have prev := test.raise_l Z hw oa lx hs cl ot tx prior earlier wr below mi
  have rx : M.MemberSubset ρ X := fun i h => tx _ (prior.unfold_l.2.1.sub_l ot _ h)
  exact prev.neg_l Z hw oa lx hs cl rx (rx _ wr) next (lev.unfold_l.2.1.2 _ ws) ws

end YesMetaZFC.SetTheory.InnerModel
