import YesMetaZFC.SetTheory.Descriptive.Partition.Tasks
open scoped YesMetaZFC.Tactic.Slim

/-! # 停机序数与短函数

固定行集后，排除所有从该行集出发的共尾函数便已足够。
序数界由编码表和任务递归决定，不预设它是正规基数。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

structure Kp_bound_d (J : kpair_convention_l.Interpretation M) (γ δ : M.Domain) : Prop where
  ord : M.IsOrdinal δ
  ne : ∃ i, M.mem i δ
  bound : ∀ f, M.IsSetFunctionFromTo J f γ δ → ∃ j, M.mem j δ ∧ ∀ i a, Rd_entry_d i a f → M.mem a j

variable {ω B F E V L R γ H K z o δ G U D : M.Domain} (run : Kt_run_d I ω B F E V L R γ H K z o δ G U D)
    (frame : Alt_base_d I ω B F E V L R) (ord : M.IsOrdinal γ)
    (rules : Mc_rules_d I ω B F E V L R γ H) (ad : AD_d I)
include run frame ord rules ad

/-- 所有解码值都首次出现在指定的阶段，不需要在各行中作选择。 -/
theoremₛ Kt_run_d.code_l {f} (fn : M.IsSetFunctionFromTo I f γ δ) :
    ∃ c, M.mem c B ∧ (∀ i, M.mem i γ → Kt_row_d H U c i) ∧
      ∀ i a, Rd_entry_d i a f → ∀ y, M.mem y U → Mc_hit_d H c i y → Ac_first_d G y a := by
  letₛ A := ⟪γ ∪ U⟫
  obtainₛ Q,rel,read := ⟪i, y ∈ A | y ∈ U ∧ ∃ a, Rd_entry_d(i,a,f) ∧ Ac_first_d(G,y,a)⟫ using I
  have total i (hi : M.mem i γ) : ∃ y, M.mem y B ∧ Rd_entry_d i y Q := by
    obtain ⟨a,ha,ia⟩ := fn.2.2 i hi
    obtain ⟨T,at'⟩ := run.chain.total a ha
    obtain ⟨y,hy,new⟩ := run.chain.fresh ha at'
    have yu := run.chain.mono_l at' run.chain.top ha y hy
    exact ⟨y,run.chain.sub at' y hy,(read i y).mpr
      ⟨(hA i).mpr (Or.inl hi),(hA y).mpr (Or.inr yu),yu,a,ia,⟨T,at',hy⟩,new⟩⟩
  obtain ⟨c,hc,ok,rows⟩ := rules.code_l Z frame ord ad total
  refine ⟨c,hc,fun i hi => ?_,?_⟩
  · obtain ⟨y,hy,hit⟩ := rows i hi
    exact ⟨y,((read i y).mp (ok i hi y hy hit)).2.2.1,hit⟩
  · intro i a ia y hy hit
    have hi := (fn.2.1 i).mpr ⟨a,ia⟩
    obtain ⟨_,_,_,b,ib,h⟩ := (read i y).mp (ok i hi y (run.chain.sub run.chain.top y hy) hit)
    exact fn.1.2 i b a ib ia ▸ h

theoremₛ Kt_run_d.regular_l : Kp_bound_d I γ δ := by
  refine ⟨run.chain.ord,run.ne_l Z,fun f fn => ?_⟩
  obtain ⟨c,hc,all,read⟩ := run.code_l Z frame ord rules ad fn
  obtain ⟨j,W,hj,early,rows⟩ := run.collect_l Z hc all
  refine ⟨j,hj,?_⟩
  intro i a ia
  obtain ⟨y,hy,hit⟩ := rows i ((fn.2.1 i).mpr ⟨a,ia⟩)
  obtain ⟨b,bj,T,bt,yt⟩ := (early y).mp hy
  have bd := run.chain.ord.transitive j hj b bj
  have first := read i a ia y (run.chain.mono_l bt run.chain.top bd y yt) hit
  rcases run.chain.first_le_l Z (fn.output_mem_of_pairMember ia) bd first bt yt with eq | ab
  · exact eq.symm ▸ bj
  · exact (run.chain.ord.mem hj).transitive _ bj _ ab

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {γ δ A : M.Domain} (cap : Kp_bound_d I γ δ)
include cap

/-- 部分函数也有严格的共同界。 -/
theoremₛ Kp_bound_d.partial_l {f} (fn : M.IsSetFunction I f)
    (range : ∀ i a, Rd_entry_d i a f → M.mem i γ ∧ M.mem a δ) :
    ∃ j, M.mem j δ ∧ ∀ i a, Rd_entry_d i a f → M.mem a j := by
  obtain ⟨z,hz⟩ := cap.ne
  obtainₛ (point) g,fg,graph := ⟪i ∈ γ ↦ a ∈ δ | Rd_entry_d(i,a,f) ∨
    ((¬ ∃ b, Rd_entry_d(i,b,f)) ∧ a = z)⟫ using I
  case value =>
    intro i hi
    by_cases h : ∃ b, Rd_entry_d i b f
    · obtain ⟨b,ib⟩ := h
      exact ⟨b,(range i b ib).2,Or.inl ib,fun a ha =>
        ha.elim (fun ia => fn.2 i b a ib ia) fun bad => (bad.1 ⟨b,ib⟩).elim⟩
    · exact ⟨z,hz,Or.inr ⟨h,rfl⟩,fun a ha => ha.elim (fun ia => (h ⟨a,ia⟩).elim) (fun h => h.2.symm)⟩
  obtain ⟨j,hj,lt⟩ := cap.bound g fg
  exact ⟨j,hj,fun i a ia => lt i a ((graph i a).mpr ⟨(range i a ia).1,Or.inl ia⟩)⟩

theoremₛ Kp_bound_d.restrict_l (size : M.CardinalLessOrEqual I A γ) : Kp_bound_d I A δ := by
  obtain ⟨p,inj⟩ := size
  refine ⟨cap.ord,cap.ne,fun f fn => ?_⟩
  letₛ W := ⟪γ ∪ δ⟫
  obtainₛ g,rel,read := ⟪i, a ∈ W | ∃ t ∈ A, Rd_entry_d(t,i,p) ∧ Rd_entry_d(t,a,f)⟫ using I
  have fg : M.IsSetFunction I g := by
    refine ⟨rel.1,?_⟩
    intro i a b ia ib
    obtain ⟨_,_,s,_,si,sa⟩ := (read i a).mp ia
    obtain ⟨_,_,t,_,ti,tb⟩ := (read i b).mp ib
    exact fn.1.2 s a b sa (inj.2 t s i ti si ▸ tb)
  obtain ⟨j,hj,lt⟩ := cap.partial_l Z fg (fun i a ia => by
    obtain ⟨_,_,t,_,ti,ta⟩ := (read i a).mp ia
    exact ⟨inj.1.output_mem_of_pairMember ti,fn.output_mem_of_pairMember ta⟩)
  refine ⟨j,hj,fun t a ta => ?_⟩
  have ht := (fn.2.1 t).mpr ⟨a,ta⟩
  obtain ⟨i,hi,ti⟩ := inj.1.2.2 t ht
  exact lt i a ((read i a).mpr ⟨(hW i).mpr (Or.inl hi),(hW a).mpr (Or.inr (fn.output_mem_of_pairMember ta)),t,ht,ti,ta⟩)

theoremₛ Kp_bound_d.short_l (size : M.CardinalLessOrEqual I A γ) (ord : M.IsOrdinal A) : M.mem A δ := by
  apply Classical.byContradiction
  intro no
  have sub : M.MemberSubset δ A := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ord cap.ord with eq | lt | gt
    · exact eq ▸ fun _ h => h
    · exact (no lt).elim
    · exact ord.transitive _ gt
  obtainₛ f,rel,read := ⟪i, a ∈ δ | i = a⟫ using I
  have fn : M.IsSetFunction I f :=
    ⟨rel.1,fun i a b ia ib => ((read i a).mp ia).2.2.symm.trans ((read i b).mp ib).2.2⟩
  obtain ⟨j,hj,h⟩ := (cap.restrict_l Z size).partial_l Z fn fun i a ia =>
    ⟨sub i ((read i a).mp ia).1,((read i a).mp ia).2.1⟩
  exact KP.mem_irrefl_d (ZF.modelsKP Z) j (h j j ((read j j).mpr ⟨hj,hj,rfl⟩))

end YesMetaZFC.SetTheory.Descriptive
