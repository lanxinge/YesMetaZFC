import YesMetaZFC.SetTheory.Card.FiniteSequenceRecode
import YesMetaZFC.SetTheory.Descriptive.Tree.TreeTail
import YesMetaZFC.SetTheory.Descriptive.Game.ClosedDeterminacy
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 字母映射下树的逆像

实际分离构造逆像树。逐项复合保留前缀，故任意内部无限列属于逆像树体，
当且仅当其像属于原树体；映射无需单射或满射。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Tr_pull_d / tr_pull_m (f F T S) in M using I :=
  ⟪∀ p, p ∈ S ↔ p ∈ F ∧ (∃ q ∈ T, fseq_recode_sat_l(f, p, q))⟫

theoremₛ tr_pull_exists_l (hZF : M.Models ZF) (f F T : M.Domain) : ∃ S, Tr_pull_d I f F T S := by
  obtainₛ S, hs := ⟪p ∈ F | ∃ y ∈ T, Fseq_recode_d(f, p, y)⟫ using I
  exact ⟨S, hs⟩

variable (hZF : M.Models ZF)
include hZF

theoremₛ Tr_pull_d.tree_l {ω X Y f F G T S}
    (ff : M.IsSetFunctionFromTo I f X Y) (space : Fseq_space_d I ω X F)
    (target : Fseq_space_d I ω Y G) (tree : Tree_d G T) (pull : Tr_pull_d I f F T S) : Tree_d F S := by
  refine ⟨fun p hp => ((pull p).mp hp).1, fun p hp r hr sub => ?_⟩
  obtain_dep ⟨_, q, hq, pq⟩ := (pull p).mp hp
  obtain_dep ⟨n, hn, fr⟩ := (space r).mp hr
  obtain_dep ⟨s, fs, rs⟩ := ZF.fseq_compose_l I hZF ff fr
  exact (pull r).mpr ⟨hr, s, tree.2 q hq s ((target s).mpr ⟨n, hn, fs⟩) (rs.mono_l I pq sub), rs⟩

theoremₛ Tr_pull_d.branch_l {ω X Y f F G T S p q} (hw : M.IsOmega ω)
    (ff space target pull)
    (fp : M.IsSetFunctionFromTo I p ω X) (pq : Fseq_recode_d I f p q) : Branch_d F S p ↔ Branch_d G T q := by
  have fq := pq.function_l I hZF ff fp
  constructor
  · intro branch r hr rq
    obtain_dep ⟨n, hn, fr⟩ := (target r).mp hr
    obtain_dep ⟨s, fs, sp, _⟩ := ds_prefix_l I hZF hw fp hn
    obtain_dep ⟨v, fv, sv⟩ := ZF.fseq_compose_l I hZF ff fs
    have vq := sv.mono_l I pq ((ds_restrict_iff_l I fs fp.1).mp sp)
    have eq := ((ds_restrict_iff_l I fv fq.1).mpr vq).eq hZF.1 ((ds_restrict_iff_l I fr fq.1).mpr rq)
    obtain_dep ⟨_, t, ht, st⟩ := (pull s).mp (branch s ((space s).mpr ⟨n, hn, fs⟩) ((ds_restrict_iff_l I fs fp.1).mp sp))
    exact (st.unique_l I hZF.1 sv).trans eq ▸ ht
  · intro branch s hs sp
    obtain_dep ⟨n, hn, fs⟩ := (space s).mp hs
    obtain_dep ⟨t, ft, st⟩ := ZF.fseq_compose_l I hZF ff fs
    exact (pull s).mpr ⟨hs, t, branch t ((target t).mpr ⟨n, hn, ft⟩) (st.mono_l I pq sp), st⟩

end YesMetaZFC.SetTheory.Descriptive

/-! ## 指定旧对局或指定策略的有限历史树

两种树均由分离实际构造。它们的无限枝分别是指定对局，或所有服从策略
的对局；后者不预先要求策略获胜。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ Cg_follows_d.prefix_l {b} {ω X J σ n s f} (hw : M.IsOmega ω) (hn : M.mem n ω)
    (fs : M.IsSetFunctionFromTo I s n X) (ff : M.IsSetFunction I f)
    (sub : M.MemberSubset s f) (follows : Cg_follows_d I b ω J σ f) : Cg_follows_d I b ω J σ s := by
  have cut := (ds_restrict_iff_l I fs ff).mpr sub
  intro i hi turn h rh v hv
  have hin := fs.input_mem_of_pairMember hv
  have rs : M.IsRestrictionOf I h f i := ⟨rh.1, fun k a => (rh.2 k a).trans
    ⟨fun ⟨hk, ht⟩ => ⟨hk, (cut.2 k a).mp ht |>.2⟩,
      fun ⟨hk, hs⟩ => ⟨hk, (cut.2 k a).mpr ⟨(hw.members_areOrdinals (ZF.modelsKP hZF) n hn).transitive i hin k hk, hs⟩⟩⟩⟩
  exact follows i hi turn h rs v (hv.elim fun p hp => ⟨p, hp.1, sub p hp.2⟩)

theoremₛ hg_strategy_exists_l (b : Bool) (ω F J σ : M.Domain) :
    ∃ S, ∀ s, M.mem s S ↔ M.mem s F ∧ Cg_follows_d I b ω J σ s := by
  obtainₛ S, sep := ⟪s ∈ F | Cg_follows_d[b] (ω, J, σ, s)⟫ using I
  exact ⟨S, sep⟩

theoremₛ hg_strategy_tree_l {b} {ω X F J σ S} (hw)
    (space : Fseq_space_d I ω X F)
    (read : ∀ s, M.mem s S ↔ M.mem s F ∧ Cg_follows_d I b ω J σ s) : Tree_d F S := by
  refine ⟨fun s hs => ((read s).mp hs).1, fun s hs t ht sub => ?_⟩
  obtain_dep ⟨n, hn, ft⟩ := (space t).mp ht
  obtain_dep ⟨_, _, fs⟩ := (space s).mp ((read s).mp hs).1
  exact (read t).mpr ⟨ht, ((read s).mp hs).2.prefix_l hZF hw hn ft fs.1 sub⟩

theoremₛ hg_strategy_branch_l .. {ω X F J σ S f} (hw space read)
    (ff : M.IsSetFunctionFromTo I f ω X) : Branch_d F S f ↔ Cg_follows_d I b ω J σ f := by
  constructor
  · intro branch i hi turn h rh v hv
    obtain_dep ⟨j, succ, hj⟩ := hw.1.2 i hi
    obtain_dep ⟨t, ft, rt, _⟩ := ds_prefix_l I hZF hw ff hj
    have sub := (ds_restrict_iff_l I ft ff.1).mp rt
    have ht := branch t ((space t).mpr ⟨j, hj, ft⟩) sub
    have fh := rh.isSetFunctionFromTo ff (hw.transitive (ZF.modelsKP hZF) i hi)
    have cut := (ds_restrict_iff_l I fh ft.1).mpr
      (ds_prefix_mono_l I fh ft.1 rh rt (fun k hk => (succ k).mpr (Or.inl hk)))
    exact ((read t).mp ht).2 i hi turn h cut v ((rt.2 i v).mpr ⟨succ.predecessor_mem, hv⟩)
  · intro follows s hs sub
    obtain_dep ⟨n, hn, fs⟩ := (space s).mp hs
    exact (read s).mpr ⟨hs, follows.prefix_l hZF hw hn fs ff.1 sub⟩

include hZF in
theoremₛ hg_section_exists_l (F x : M.Domain) :
    ∃ S, ∀ s, M.mem s S ↔ M.mem s F ∧ M.MemberSubset s x := by
  obtainₛ S, sep := ⟪s ∈ F | s ⊆ x⟫
  exact ⟨S, sep⟩

theoremₛ hg_section_tree_l {F x S}
    (read : ∀ s, M.mem s S ↔ M.mem s F ∧ M.MemberSubset s x) : Tree_d F S :=
  ⟨fun s hs => ((read s).mp hs).1, fun s hs t ht sub =>
    (read t).mpr ⟨ht, fun p hp => ((read s).mp hs).2 p (sub p hp)⟩⟩

theoremₛ hg_section_branch_l {ω X F x S f} (hw space read)
    (fx : M.IsSetFunctionFromTo I x ω X) (ff : M.IsSetFunctionFromTo I f ω X) :
    Branch_d F S f ↔ f = x := by
  constructor
  · intro branch
    apply (ds_restrict_iff_l I ff fx.1).mpr ?_ |>.eq hZF.1
      ((ds_restrict_iff_l I fx fx.1).mpr (fun _ h => h))
    intro p hp
    obtain_dep ⟨i, a, pair⟩ := ff.1.1 p hp
    have ia : Rd_entry_d i a f := ⟨p, pair, hp⟩
    obtain_dep ⟨j, succ, hj⟩ := hw.1.2 i (ff.input_mem_of_pairMember ia)
    obtain_dep ⟨s, fs, cut, _⟩ := ds_prefix_l I hZF hw ff hj
    have hs := branch s ((space s).mpr ⟨j, hj, fs⟩) ((ds_restrict_iff_l I fs ff.1).mp cut)
    obtain_dep ⟨q, pq, hq⟩ := (cut.2 i a).mpr ⟨succ.predecessor_mem, ia⟩
    exact (I).unique pq pair ▸ ((read s).mp hs).2 q hq
  · rintro rfl s hs sub
    exact (read s).mpr ⟨hs, sub⟩

include hZF in
theoremₛ tree_inter_exists_l (T U : M.Domain) :
    ∃ S, ∀ s, M.mem s S ↔ M.mem s T ∧ M.mem s U := by
  let ρ : Env M 1 := ⟨fun _ => U, fun _ => U⟩
  let φ : UnarySchema 1 := { code := .mem 0 1 }
  balance [ZF.separation_exists_d]

theoremₛ tree_inter_l {F T U S} (t : Tree_d F T) (u : Tree_d F U)
    (read : ∀ s, M.mem s S ↔ M.mem s T ∧ M.mem s U) : Tree_d F S :=
  ⟨fun s hs => t.1 s ((read s).mp hs).1, fun s hs r hr sub =>
    (read r).mpr ⟨t.2 s ((read s).mp hs).1 r hr sub, u.2 s ((read s).mp hs).2 r hr sub⟩⟩

theoremₛ tree_inter_branch_l {F T U S f}
    (read) :
    Branch_d F S f ↔ Branch_d F T f ∧ Branch_d F U f :=
  ⟨fun h => ⟨fun s hs sub => ((read s).mp (h s hs sub)).1,
    fun s hs sub => ((read s).mp (h s hs sub)).2⟩,
    fun h s hs sub => (read s).mpr ⟨h.1 s hs sub, h.2 s hs sub⟩⟩

end YesMetaZFC.SetTheory.Descriptive
