import YesMetaZFC.SetTheory.Pmax.Condition.FamilyPrepared
import YesMetaZFC.SetTheory.Collapse.EmbeddingFixed

/-! # 在实际传递末行读取准备条件的参数像 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 当原历史已经给出传递末行，准备条件的坍塌腿就在该行计算。
    这把整条历史的参数迹落实到原文中用于搬运见证的指定箭头。 -/
theorem Co_prepared_q_d.trace_history_l {ω Ω A z X p s x α T N G H i d Y R j : M.Domain}
    {v : Fin 29 → M.Domain} (q : Co_prepared_q_d CM ω Ω A z X p s x v) (hw : M.IsOmega ω)
    (bound : ∀ u, M.mem u α → u = Ω ∨ M.mem u Ω)
    (diag : It_diagram_d I ω α T N G)
    (lin : ∀ k l, M.mem l α → M.mem k l → Rd_entry_d k l T)
    (root : Rd_entry_d z q.c N) (steps : Il_input_successors_d Z ω α N G z q.k.val q.J.val H)
    (lim : Il_input_limits_d Z α N G)
    (last : Rd_entry_d i d N) (tr : M.TransitiveSet Y) (src : Smem_d I d Y R) (leg : It_map_d G z i j) :
    ∃ B, M.mem B Y ∧ Rd_entry_d q.A₀ B j ∧ (∀ t, M.mem t B ↔ M.mem t A ∧ M.mem t Y) := by
  obtain ⟨D,c,S,k,B,trD,dst,_,collapsed,bD,ab,trace,_⟩ :=
    q.stages α T N G H i bound diag lin root steps lim ((diag.model_domain i).mpr ⟨d,last⟩)
  obtain ⟨a,U,L,p,h,ia,model,map,bij,hm,entries⟩ := collapsed
  have ea := diag.model_function.2 i a d ia last
  subst a
  obtain ⟨eU,eL⟩ := smdl_unique_l I model src.1
  subst U L
  have ep := diag.map_unique_l Z map leg
  subst p
  have rel a b u w (aU : Rd_entry_d a u h) (bW : Rd_entry_d b w h) :=
    hm.member_l I Z hw src dst aU bW
  obtain ⟨sub,fix⟩ := mem_embedding_fixed_l Z tr bij.1 rel trD (fun y hY => (bij.2 y hY).imp fun _ h => h.2)
  have sub' : M.MemberSubset Y D := by
    intro y hy
    obtain ⟨u,hu,yu⟩ := bij.1.1.2.2 y hy
    have eq := bij.1.2 y u u yu (fix u hu)
    exact eq.symm ▸ hu
  have eq := Z.1.eq_of_same_members _ _ fun y => ⟨sub y,sub' y⟩
  subst D
  obtain ⟨a,aa,ba⟩ := (entries q.A₀ B).mp ab
  have eq := bij.1.1.1.2 a a B (fix a (bij.1.1.input_mem_of_pairMember ba)) ba
  exact ⟨B,bD,eq ▸ aa,trace⟩

end YesMetaZFC.SetTheory.Pmax
