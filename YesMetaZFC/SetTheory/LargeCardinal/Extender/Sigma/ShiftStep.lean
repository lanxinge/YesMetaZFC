import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ShiftBlocks
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCardinal

/-! # 正次数复制步骤的方块、整表与基数
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' g P P' x y a b δ A V n h H : M.Domain}
variable {D D' F F' u v α β μ m E E' B B' J L s c' U W G N V' : M.Domain}
variable {W' H' U' A' ρ σ τ S' π ν θ L' G' α' R' K J' ν' l e' j' μ' : M.Domain}

/-- 同一次复制在常值图和所有有限支撑上的值。 -/
structure Ej_copy_d (l : M.Models KP) (ω L L' π s j j' τ : M.Domain)
    (su : Spred_d (kp_pair_l l) c' U A' R') (sv : Spred_d (kp_pair_l l) e' U' B' S') : Prop where
  first : Spred_s1map_d (kp_pair_l l) c' R' e' S' τ su.1 sv.1
  cards : Ra_cards_d U U' τ
  diagonal : ∀ x y u v, Rd_entry_d x y π → Rd_entry_d x u j → Rd_entry_d y v j' → Rd_entry_d u v τ
  seed : ∀ m a b, M.mem m ω → Co_inj0_d m L a → Cp0_d m L L' a s b → Rd_entry_d a b τ

/-- 作用次数的存在块与末行真表。表的保证范围写成逐点像的并，
使投射上界尚未确定的商也可以使用。 -/
structure Ej_degree_d (l : M.Models KP) (ω n ρ α α' j τ D D' μ' : M.Domain)
    (su : Spred_d (kp_pair_l l) c' U A' R') (sv : Spred_d (kp_pair_l l) e' U' B' S') : Prop where
  tables : ∀ ν, Ra_image_union_d j ρ ν → Rth_lift_d τ D ν D' μ'
  blocks : ∀ m W ν W' ν', M.SuccessorOf n m → Rth_level_d l ω c' U α m W ν →
    Rth_level_d l ω e' U' α' m W' ν' → Rg_map_d su sv W ν W' ν' τ

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {g h : Ru_kind M}
variable (src : Eu_action_d k ω c X A R d H P L F G V U J c' A' R' j g) (dst : Eu_action_d k ω e Y B S δ H' P' L' F' G' V' U' J' e' B' S' j' h)
include Z src dst
variable (shift : Ej_map_d k ω c X A R d H P e Y B S δ H' P' d' π g h)
include shift
variable (inj : Co_inj0_d L L' s) (push : Ew_push_d ω L L' F F' π s)
include inj push

/-- 指定两次实际作用后，剩下的构造不再需要原始码上的任何选择。 -/
theoremₛ Ej_map_d.copy_l :
    ∃ N τ, Ej_motion_d shift L L' s G G' N ∧ Ew_square_d J N J' τ ∧ Ej_copy_d k ω L L' π s j j' τ src.quot.target dst.quot.target := by
  haveₛ⟨N,motion⟩ := shift.motion_l Z inj src.quot.raw dst.quot.raw
  haveₛ⟨τ,sq,elem⟩ := motion.collapse_l Z shift inj push src.quot dst.quot
  have emb : Spred_s1_emb_d I U A' U' B' τ := ⟨c',R',e',S',src.quot.target,dst.quot.target,elem⟩
  exact ⟨N,τ,motion,sq,elem,emb.cards_l Z src.quot.collapse.transitive dst.quot.collapse.transitive,
    fun _ _ _ _ => motion.diagonal_l Z shift inj src.quot dst.quot sq src.diagonal dst.diagonal,
    fun _ _ _ => motion.seed_l Z shift inj src.quot dst.quot sq src.seeds dst.seeds⟩

variable (tag : Ru_at_d k ω c X θ n g) (tag' : Ru_at_d k ω e Y β n h)
    (top : Ru_top_d k ω c X θ d n E ρ g) (high : Ru_top_d k ω e Y β δ n E' σ h)
    (lift : Rth_lift_d π E ρ E' σ)
    (hu : Ra_height_d α U) (hu' : Ra_height_d α' U')
    (low : Rth_level_d k ω c' U α n D μ) (upper : Rth_level_d k ω e' U' α' n D' μ')
    (names : Ej_low_d k ω src.quot.source.model g) (more : Ej_low_d k ω dst.quot.source.model h)
include tag tag' top high lift hu hu' low upper names more

theoremₛ Ej_motion_d.degree_l (motion : Ej_motion_d shift L L' s G G' N) (sq : Ew_square_d J N J' τ)
    (elem : Spred_s0map_d I c' R' e' S' τ src.quot.target.1 dst.quot.target.1) :
    Ej_degree_d k ω n ρ α α' j τ D D' μ' src.quot.target dst.quot.target := by
  refine ⟨fun _ => motion.lift_l Z src dst shift inj sq elem tag tag' top high lift hu hu' low upper names more,?_⟩
  intro m W ν W' ν' su left right
  have hw := shift.src.omega
  have om := hw.members_areOrdinals k m left.unfold_l.1
  cases g with
  | one =>
    change Num_d 0 n at tag
    exact (tag _ su.predecessor_mem).elim
  | step _ _ _ _ =>
    obtain ⟨rfl,mn,_⟩ := tag
    obtain rfl := su.predecessor_eq Z.1 om mn
    cases h with
    | one =>
      change Num_d 0 n at tag'
      exact (tag' _ su.predecessor_mem).elim
    | step _ _ _ _ =>
      obtain ⟨rfl,mn',_⟩ := tag'
      obtain rfl := su.predecessor_eq Z.1 om mn'
      exact fun {_ _} pr hc {_ _} val =>
        ej_blocks_l Z src dst shift inj push motion sq hu hu' left right names more pr hc val

end YesMetaZFC.SetTheory.LargeCardinal
