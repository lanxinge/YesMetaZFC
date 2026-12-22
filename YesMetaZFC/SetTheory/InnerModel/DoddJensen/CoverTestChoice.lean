import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTestStock
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverHighChoice

/-! # 高阶代表的逐行选择

一个有界矩阵允许在整个 X 上找见证。送给低层映射的是成功集合，
送给提升的是逐行选出的函数图。只有前者必须属于 Jη。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω R η L a X Y N r v D : M.Domain} {n : Nat}

namespace Dj_test_m
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
variable (h : Dj_test_m k ω R η L a X Y N r)
  (ve : M.mem v η) (pool : ∀ f, M.mem f D ↔ Fn0_d v X f ∧ M.mem f h.Ξ)
include h

theoremₛ terms_l (f : Fin n → M.Domain) (good : ∀ j, M.mem (f j) h.Ξ) :
    ∃ p : Fin n → M.Domain, (∀ j, M.mem (p j) X) ∧
      ∀ i (e : Fin n → M.Domain), (∀ j, Rd_entry_d i (e j) (f j)) →
        ∀ j, Ra_tm_d k X h.S (p j) i (e j) := by
  obtain_dep ⟨p,read⟩ := dj_fin_rows_l fun j => h.term_l Z (good j)
  exact ⟨p,fun j => (read j).1,fun i e he j => (read j).2 i (e j) (he j)⟩

include ve pool

theoremₛ trace_l (f : Fin n → M.Domain) (fd : ∀ j, M.mem (f j) D) {φ : Formula 1 n}
    (hd : φ.IsDelta0) (cl : φ.FreeClosed) :
    ∃ W, M.mem W L ∧ ∀ i, M.mem i W ↔ M.mem i v ∧ Dj_point_d f φ i := by
  obtain_dep ⟨p,px,run⟩ := h.terms_l Z f fun j => ((pool _).mp (fd j)).2
  obtain_dep ⟨q,qx,truth⟩ := h.grade.truth_l Z h.omega h.ordinal h.level
    (ja_value_closed_l K h.ordinal h.level) (ra_order_coherence_l K h.index h.order).2.1 h.model p px hd cl
  let T := h.T
  obtainₛ W,cut := ⟪i ∈ v | Ra_pos_d(X,T,q,i)⟫
  have fn := fun j => ((pool _).mp (fd j)).1
  refine ⟨W,h.degree.low_l h.next.predecessor_mem h.grade ve ⟨q,qx,cut⟩,
    fun i => (cut i).trans (and_congr_right fun iv => ?_)⟩
  obtain_dep ⟨e,he⟩ := dj_point_coords_l fn iv
  exact (truth i ((h.base_l Z).trans v (h.low_l Z ve) i iv) ⟨e,fun _ => i⟩ (run i e he)).trans
    (dj_point_env_l fn iv e he φ).symm

/-- 统一见证不受任何层内集合界的限制。 -/
theoremₛ choose_l (f : Fin n → M.Domain) (fd : ∀ j, M.mem (f j) D) {φ : Formula 1 (n+1)}
    (hd : φ.IsDelta0) (cl : φ.FreeClosed) :
    ∃ W g, M.mem W L ∧ M.mem g D ∧
      (∀ i, M.mem i W ↔ M.mem i v ∧ Dj_witness_d X f φ i) ∧
      ∀ i, M.mem i W → Dj_point_d (Fin.cases g f) φ i := by
  obtain_dep ⟨p,px,run⟩ := h.terms_l Z f fun j => ((pool _).mp (fd j)).2
  obtain_dep ⟨q,z,qx,zx,ask⟩ := h.grade.pick_l Z h.omega h.ordinal h.level
    (ja_value_closed_l K h.ordinal h.level) (ra_order_coherence_l K h.index h.order).2.1 h.model p px hd cl
  obtain_dep ⟨g,gd,val⟩ := h.realize_l Z ve pool zx
  let T := h.T
  obtainₛ W,cut := ⟪i ∈ v | Ra_pos_d(X,T,q,i)⟫
  have fn := fun j => ((pool _).mp (fd j)).1
  have row i (iv : M.mem i v) (e : Fin n → M.Domain) (he : ∀ j, Rd_entry_d i (e j) (f j)) :=
    ask i ((h.base_l Z).trans v (h.low_l Z ve) i iv) ⟨e,fun _ => i⟩ (run i e he)
  refine ⟨W,g,h.degree.low_l h.next.predecessor_mem h.grade ve ⟨q,qx,cut⟩,gd,?_,?_⟩
  · intro i
    refine (cut i).trans (and_congr_right fun iv => ⟨fun hit => ?_,?_⟩)
    · obtain_dep ⟨e,he⟩ := dj_point_coords_l fn iv
      exact ⟨e,he,(row i iv e he).1.mp hit⟩
    · rintro ⟨e,he,yes⟩
      exact (row i iv e he).1.mpr yes
  · intro i iw
    obtain ⟨iv,hit⟩ := (cut i).mp iw
    obtain_dep ⟨e,he⟩ := dj_point_coords_l fn iv
    obtain ⟨success,select⟩ := row i iv e he
    obtain_dep ⟨y,zy,good⟩ := select (success.mp hit)
    let ρ := (⟨e,fun _ => i⟩ : Env M n).push y
    exact ⟨ρ.bound,Fin.cases ((val i iv y).mpr zy) he,good⟩

end Dj_test_m
end YesMetaZFC.SetTheory.InnerModel
