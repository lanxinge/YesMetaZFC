import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SourceProjection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDescent
import YesMetaZFC.SetTheory.Descriptive.Tree.TreeWellFounded

/-! # 有限测试的延长关系及其非良基性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}
variable {ω X R d f i a A n z t h u w α m B s T U ρ K : M.Domain}

/-- 较长的测试必须通过此前所有长度的检查。这样 T 本身无须向前缀封闭。 -/
set_predicate Eb_next_d / eb_next_m (ω d T t s) in M :=
  ⟪∃ n ∈ ω, ∃ m ∈ ω, Fn0_d(n,d,s) ∧ Fn0_d(m,d,t) ∧ n ∈ m ∧ s ⊆ t ∧
    ∀ i ∈ m, ∃ u ∈ T, Fn0_d(i,d,u) ∧ u ⊆ t⟫

theoremₛ eb_next_delta_l {l} (ω d T t s : Term l) : (eb_next_m ω d T t s).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .conj (fn0_delta_l ..) <| .conj (fn0_delta_l ..) <|
    .conj (.mem ..) <| .conj (.atom ..) <| .forallMem _ <| .existsMem _ <|
      .conj (fn0_delta_l ..) (.atom ..)

set_predicate Eb_links_d / eb_links_m (ω d T R) in M :=
  ⟪∀ s ∈ T, ∀ t ∈ T, rd_entry0_sat_l(t,s,R) ↔ Eb_next_d(ω,d,T,t,s)⟫

theoremₛ eb_links_delta_l {l} (ω d T R : Term l) : (eb_links_m ω d T R).IsDelta0 :=
  .forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (eb_next_delta_l ..)))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ eb_links_l (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d A α X)
    (wx : M.mem ω X) (dx : M.mem d X) (tx : M.mem T X) :
    ∃ R, M.mem R X ∧ Eb_links_d ω d T R := by
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ set! (s t w d T) ⟪⌜eb_next_m⌝ₚ(w,d,T,t,s)⟫
    delta0 := deltaₛ eb_next_delta_l .. }
  let ρ := envₛ[ω,d,T]
  have sat t s : φ.toBinarySchema.denote ρ t s ↔ Eb_next_d ω d T t s :=
    readₛ eb_next_sat_l Z.1 ..
  haveₛ⟨R,read⟩ := rw_rel_exists_l k φ ρ T
  have tr := ja_value_trans_l K lx
  have pars : ∀ i, M.mem (ρ.bound i) X := by rowₛ
  haveₛ⟨U,ux,_,ru⟩ := rw_rel_enclosed_l k (ja_value_closed_l K oa lx).1 tr φ ρ
    (fun i => ja_transitive_enclosure_l Z lx (pars i)) (ja_transitive_enclosure_l Z lx tx) read
  exact ⟨R,tr _ ux _ ru,fun s st t tt => (read.entry_l k).trans
    ((and_iff_right tt).trans ((and_iff_right st).trans (sat t s)))⟩

/-- 一条外部分支的各个前缀组成无极小元子集。不要求该分支属于目标模型。 -/
theoremₛ Eb_d.ill_l (hw : M.IsOmega ω) (links : Eb_links_d ω d T R)
    (branch : Eb_d ω d T f) : ¬ Wf_rel_d T R := by
  obtainₛ B,cut := ⟪s ∈ T | s ⊆ f ∧ ∃ n ∈ ω, Fn0_d(n,d,s)⟫
  haveₛ⟨z,_,zw⟩ := hw.1.1
  haveₛ⟨a,at',fa,af⟩ := branch.2 _ zw
  intro wf
  haveₛ⟨s,sb,min⟩ := wf B (fun _ h => ((cut _).mp h).1)
    ⟨a,(cut _).mpr ⟨at',af,z,zw,fa⟩⟩
  haveₛ⟨st,sf,n,nw,fs⟩ := (cut _).mp sb
  haveₛ⟨m,succ,mw⟩ := hw.1.2 _ nw
  haveₛ⟨t,tt,ft,tf⟩ := branch.2 _ mw
  have sub {i u} (iu : Fn0_d i d u) (uf : M.MemberSubset u f) (im : M.MemberSubset i m) :
      M.MemberSubset u t :=
    ds_prefix_mono_l I (fn0_function_l k iu) (fn0_function_l k ft).1
      ((ds_restrict_iff_l I (fn0_function_l k iu) (fn0_function_l k branch.1).1).mpr uf)
      ((ds_restrict_iff_l I (fn0_function_l k ft) (fn0_function_l k branch.1).1).mpr tf) im
  apply min t ((cut _).mpr ⟨tt,tf,m,mw,ft⟩)
  refine (links s st t tt).mpr ⟨n,nw,m,mw,fs,ft,succ.predecessor_mem,
    sub fs sf (fun _ h => (succ _).mpr (.inl h)),fun i im => ?_⟩
  haveₛ⟨u,ut,fu,uf⟩ := branch.2 _ ((hw.isOrdinal k).transitive _ mw _ im)
  exact ⟨u,ut,fu,sub fu uf (((hw.isOrdinal k).mem mw).transitive _ im)⟩

end YesMetaZFC.SetTheory.LargeCardinal
