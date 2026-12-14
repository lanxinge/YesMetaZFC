import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderTrace
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderMinimum
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderTerms

/-! # 在承载层内同时选取一族像内见证
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {Λ ω κ X U δ Y V j A G : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 逐行给出原层中的解，按目标层的规范良序在承载层内统一选择。
非活动行取目标指标 δ，故所得代表仍处处落在原图的像里。 -/
theoremₛ Dj_base_d.select_l {γ ε S}
    (s : Dj_base_d k γ X U ε Y V j) (ly : Ra_level_d V Y)
    (cy : M.mem Y Λ) (cv : M.mem V Λ)
    (ran : ∀ y, M.mem y A ↔ ∃ x, Rd_entry_d x y j)
    (pool : Dj_pool_d Λ κ A G) {n} (h : Fin n → M.Domain) (hg : ∀ t, M.mem (h t) G)
    (cs : M.mem S Λ) (sk : M.MemberSubset S κ) (φ : Delta0UnarySchema n)
    (total : ∀ i, M.mem i S → ∀ x y : Fin n → M.Domain,
      (∀ t, Rd_entry_d i (y t) (h t)) → (∀ t, Rd_entry_d (x t) (y t) j) →
        ∃ u, M.mem u X ∧ φ.denote ⟨x, fun _ => i⟩ u) :
    ∃ r, M.mem r G ∧ ∀ i, M.mem i S → Dj_point_d (Fin.cases r h) φ.code.erase i := by
  obtain_dep ⟨b, ob, level⟩ := ly
  obtain_dep ⟨β, P, oβ, order, cp⟩ := pool.1.order_l Z cy cv ob level
  have wo := (ra_order_coherence_l K oβ order).2.1
  have fn := (s.inject_l Z).1
  have sub : M.MemberSubset A Y := fun y ya => ((ran y).mp ya).elim fun _ xy => fn.output_mem_of_pairMember xy
  have ea := (ran ε).mpr ⟨γ, s.move⟩
  have ey := sub ε ea
  have ff t := ((pool.2 _).mp (hg t)).1
  have val i v t (iv : Rd_entry_d i v (h t)) := sub v ((ff t).bound_l iv).2
  let η : Env M (n+3) := ⟨Fin.cases S (Fin.cases ε (Fin.cases Y h)), fun _ => ε⟩
  obtain_dep ⟨ψ, read⟩ := dj_choice_schema_l k (S := S) (D := ε) h val φ.code.erase φ.delta0 φ.code.closed
  have ex i (ik : M.mem i κ) : ∃ v, M.mem v A ∧ Rw_fiber_min_d (ψ.denote η) Y P v i := by
    by_cases hi : M.mem i S
    · obtain_dep ⟨y, iy⟩ := Classical.axiomOfChoice (fun t => (ff t).2.1 i ik)
      obtain_dep ⟨x, xy⟩ := Classical.axiomOfChoice (fun t => (ran _).mp (iy t).1)
      have row t := (iy t).2
      obtain_dep ⟨u, v, uv, sat, least⟩ := s.minimum_l Z ob level oβ order φ
        ⟨x, fun _ => i⟩ ⟨y, fun _ => i⟩ xy (total i hi x y row xy)
      refine ⟨v, (ran v).mpr ⟨u, uv⟩, fn.output_mem_of_pairMember uv,
        (read v i).mpr (.inl ⟨hi, y, row, (UnarySchema.denote_iff ..).mp sat⟩), ?_⟩
      intro w wy lt test
      obtain_dep ⟨_, z, iz, ok'⟩ := ((read w i).mp test).resolve_right fun e => e.1 hi
      have eq : z = y := funext fun t => (fn0_function_l k (ff t)).1.2 i _ _ (iz t) (row t)
      subst z
      exact least w wy lt ((UnarySchema.denote_iff ..).mpr ok')
    · refine ⟨ε, ea, ey, (read ε i).mpr (.inr ⟨hi, rfl⟩), ?_⟩
      intro w _ lt test
      have eq := (((read w i).mp test).resolve_left fun e => hi e.1).2
      exact wo.linear.2.1.1 ε ey (eq ▸ lt)
  obtain_dep ⟨_,_,o,lb⟩ := pool.1.2
  obtain_dep ⟨r, cr, fr, pick⟩ := ja_bounded_choice_l Z o lb pool.1.1 cy cp wo ψ η
    (Fin.cases cs (Fin.cases (pool.1.trans_l Z Y cy _ ey) (Fin.cases cy (fun t => ((pool.2 _).mp (hg t)).2))))
    (fun i ik => (ex i ik).imp fun _ q => ⟨q.2.1, q.2.2.1⟩)
  refine ⟨r, (pool.2 r).mpr ⟨fr.retarget_l ?_, cr⟩, ?_⟩
  · intro i v iv
    obtain_dep ⟨w, wa, min⟩ := ex i (fr.bound_l iv).1
    exact rw_fiber_min_unique_l k wo min ((pick i v).mp iv |>.2) ▸ wa
  · intro i hi
    obtain_dep ⟨v, _, iv⟩ := fr.2.1 i (sk i hi)
    obtain_dep ⟨_, y, iy, sat⟩ := ((read v i).mp ((pick i v).mp iv |>.2).2.1).resolve_right fun e => e.1 hi
    refine ⟨Fin.cases v y, Fin.cases iv iy, ?_⟩
    exact (Formula.closed_env_l _ φ.code.closed (funext (Fin.cases rfl (fun _ => rfl)))).mp sat

end YesMetaZFC.SetTheory.InnerModel
