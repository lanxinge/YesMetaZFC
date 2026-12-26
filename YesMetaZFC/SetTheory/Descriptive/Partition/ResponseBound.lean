import YesMetaZFC.SetTheory.Descriptive.Partition.RowBound
open scoped YesMetaZFC.Tactic.Slim

/-! # 应答的单调严格上界 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

structure Kp_jump_d (J : kpair_convention_l.Interpretation M) (δ m : M.Domain) : Prop where
  ord : M.IsOrdinal δ
  fn : M.IsSetFunctionFromTo J m δ δ
  step : ∀ {a j}, Rd_entry_d a j m → M.mem a j
  mono : ∀ {a j c k}, Rd_entry_d a j m → Rd_entry_d c k m → M.mem a c → j = k ∨ M.mem j k

variable (J : kpair_convention_l.Interpretation M) (b : Bool) in
set_predicate Kp_target_d / kp_target_m (ω B F E V L R γ H r G a j) in M using J :=
  ⟪a ∈ j ∧ ∃ T W, Rd_entry_d(a,T,G) ∧ (∀ y, y ∈ W ↔ Ac_before_d(G,j,y)) ∧
    Kt_check_d[b] (ω,B,F,E,V,L,R,γ,H,r,T,W)⟫

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω B F E V L R γ H K z o δ G U D : M.Domain} (run : Kt_run_d I ω B F E V L R γ H K z o δ G U D)
include run

theoremₛ Kt_run_d.jump_l (b : Bool) {r} (hr : M.mem r B)
    (legal : Kt_check_d I b ω B F E V L R γ H r U U) :
    ∃ m, Kp_jump_d I δ m ∧ ∀ a j, Rd_entry_d a j m → Kp_target_d I b ω B F E V L R γ H r G a j := by
  have ord := run.chain.ord
  obtainₛ (point) m,fn,read := ⟪a ∈ δ ↦ j ∈ δ |
    j ∈ δ ∧ Kp_target_d[b] (ω,B,F,E,V,L,R,γ,H,r,G,a,j) ∧
    (∀ k ∈ j, ¬ Kp_target_d[b] (ω,B,F,E,V,L,R,γ,H,r,G,a,k))⟫ using I
  case total =>
    intro a ha
    obtain ⟨T,at'⟩ := run.chain.total a ha
    obtain ⟨j,W,hj,aj,early,test⟩ := run.bound_l Z b hr legal ha at'
    letₛ X := ⟪k ∈ δ | Kp_target_d[b] (ω,B,F,E,V,L,R,γ,H,r,G,a,k)⟫ using I
    obtain ⟨k,hk,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
      ⟨j,(hX j).mpr ⟨hj,aj,T,W,at',early,test⟩⟩
    obtain ⟨kd,tk⟩ := (hX k).mp hk
    have low v (vk : M.mem v k) (t : Kp_target_d I b ω B F E V L R γ H r G a v) :=
      min v ((hX v).mpr ⟨ord.transitive _ kd _ vk,t⟩) vk
    exact ⟨k,kd,tk,low⟩
  case unique =>
    rintro a ha j l ⟨jd,tj,no⟩ ⟨ld,tl,low⟩
    rcases ord.compare_eq_l Z.1 jd ld with eq | jl | lj
    · exact eq
    · exact (low j jl tj).elim
    · exact (no l lj tl).elim
  refine ⟨m,⟨ord,fn,fun {a j} aj => ((read a j).mp aj).2.2.1.1,?_⟩,
    fun a j aj => ((read a j).mp aj).2.2.1⟩
  intro a j c k aj ck ac
  obtain ⟨ha,_,_,least⟩ := (read a j).mp aj
  obtain ⟨_,_,⟨_,T,W,ct,early,test⟩,_⟩ := (read c k).mp ck
  have kd := fn.output_mem_of_pairMember ck
  rcases ord.compare_eq_l Z.1 (fn.output_mem_of_pairMember aj) kd with eq | jk | kj
  · exact Or.inl eq
  · exact Or.inr jk
  · obtain ⟨S,as'⟩ := run.chain.total a ha
    have ak := (ord.mem kd).transitive _ (show M.mem c k from ((read c k).mp ck).2.2.1.1) _ ac
    exact (least k kj ⟨ak,S,W,as',early,fun x hx u hu ans i hi h =>
      test x hx u hu ans i hi (h.mono_l (run.chain.mono_l as' ct ac))⟩).elim

end YesMetaZFC.SetTheory.Descriptive
