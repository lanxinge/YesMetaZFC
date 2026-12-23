import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.SelectionStep
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.IndexObstruction

/-! # 按同一临界点的历史行号选取后续扩张子
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω c e R S d i x b V H F q p α β μ L Q s T U G : M.Domain}
variable {N ξ ζ T' G' R' O : M.Domain}

variable (l : M.Models KP) in
/-- 在新作用发生之前读取规则。只比较临界点相同的行。 -/
set_predicate Itp_admit_d / itp_admit_m (ω T O G R ζ N d U) in M using l,l.1 :=
  ⟪∀ ξ ∈ ζ, ∀ p L F, rd_entry0_sat_l(ξ,p,R) → It_payload_d(p,d,L,F) →
    L ⊆ U ∧ Ra_card_d(L,N) ∧ ∃ x ∈ L, ¬ Itp_reach_d(ω,T,O,G,R,ξ,x)⟫

variable (l : M.Models KP) in
set_predicate Itp_indexed_d / itp_indexed_m (ω T O G R) in M using l,l.1 :=
  ⟪∀ ζ q d U H b N S, rd_entry0_sat_l(ζ,q,R) → It_payload_d(q,d,U,H) →
    rd_entry0_sat_l(ζ,b,O) → kpair0_sat_l(b,N,S) → Itp_admit_d(ω,T,O,G,R,ζ,N,d,U)⟫

theoremₛ Itp_indexed_d.empty_l (empty : ∀ x, ¬ M.mem x R) :
    Itp_indexed_d ω T O G R := by
  rintro _ _ _ _ _ _ _ _ ⟨p,_,pr⟩
  exact (empty p pr).elim

theoremₛ Itp_indexed_d.sound_l (k : M.Models KP) (idx : Itp_indexed_d ω T O G R) :
    ¬ Itp_bad_index_d ω T O G R := by
  rintro ⟨ξ,ζ,xz,p,q,d,L,F,U,H,b,N,S,xp,pay,zq,pay',zb,key,bad⟩
  haveₛ⟨sub,card,x,xl,miss⟩ := idx _ _ _ _ _ _ _ _ zq pay' zb key _ xz _ _ _ xp pay
  rcases bad with ul | ⟨μ,ml,num⟩ | all
  · exact KP.mem_irrefl_d k _ (sub _ ul)
  · exact card.2.2 _ ml num
  · exact miss (all _ xl)

variable {O' : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R) (next : It_tree_d Z ω c β T' O' G' R')
include tree next

section
variable (keep : Itp_prefix_d α T O G R T' O' G' R')
include keep

/-- 未来节点不会追溯改变某一行的可用性。 -/
theoremₛ Itp_prefix_d.admit_iff_l (za : M.mem ζ α) (N d U : M.Domain) :
    Itp_admit_d ω T' O' G' R' ζ N d U ↔ Itp_admit_d ω T O G R ζ N d U := by
  refine forall_congr' fun ξ => imp_congr_right fun xz =>
    forall_congr' fun p => forall_congr' fun L => forall_congr' fun F => ?_
  rw [keep.earlier_move_l Z tree next za xz p]
  exact imp_congr_right fun _ => imp_congr_right fun _ => and_congr Iff.rfl
    (and_congr Iff.rfl (exists_congr fun x =>
      and_congr Iff.rfl (not_congr (keep.reach_iff_l Z tree next za xz x))))

theoremₛ Itp_prefix_d.old_index_l (idx : Itp_indexed_d ω T O G R) (zq : Rd_entry_d ζ q R)
    (used : It_payload_d q d U H) (zb : Rd_entry_d ζ b O') (key : KPair_d M b N S) :
    Itp_admit_d ω T' O' G' R' ζ N d U := by
  haveₛ⟨s,sa,sz⟩ := (tree.move_domain ζ).mp ⟨q,zq⟩
  have za := tree.diagram.order.ordinal.transitive _ sa _ sz.predecessor_mem
  exact (keep.admit_iff_l Z tree next za _ _ _).mpr
    (idx _ _ _ _ _ _ _ _ zq used ((keep.model_iff_l Z tree next za _).mp zb) key)
end

/-- 后继阶段只需在原树上检验新提议，没有要求新树预先满足全局条件。 -/
theoremₛ It_extension_d.indexed_l (ext : It_extension_d α ξ i T O G R β T' O' G' R')
    (idx : Itp_indexed_d ω T O G R) (move : Rd_entry_d ξ p R')
    (xb : Rd_entry_d ξ b O) (key : KPair_d M b N S) :
    Itp_indexed_d ω T' O' G' R' ↔
      ∀ d L F, It_payload_d p d L F → Itp_admit_d ω T O G R ξ N d L := by
  have keep := ext.prefix_l Z
  have xa := (tree.diagram.model_domain _).mpr ⟨b,xb⟩
  have new := keep.models _ _ xb
  constructor
  · intro all d L F pay
    exact (keep.admit_iff_l Z tree next xa _ _ _).mp (all _ _ _ _ _ _ _ _ move pay new key)
  intro check ζ q d L H e V Q zq used ze ev
  by_cases eq : ζ = ξ
  · subst ζ
    obtain rfl := next.move_function.2 _ _ _ move zq
    obtain rfl := next.diagram.model_function.2 _ _ _ new ze
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key ev
    exact (keep.admit_iff_l Z tree next xa _ _ _).mpr (check _ _ _ used)
  exact keep.old_index_l Z tree next idx ((ext.2.2.2.2.2 _ _ eq).mp zq) used ze ev

end YesMetaZFC.SetTheory.LargeCardinal
