import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseProjectedReserve

/-! # 在同一阶段预留固定谓词与短鼠的反证

每个参数三元组 (τ,R,N) 保留两份可数的反证坐标、一条原始临界列，
以及第 ω 站的参数所确定的全部序型列。三者合计不超过前缀的无限大小界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ ν W P A j τ R N O : M.Domain}

section
variable (l : M.Models KP)

/-- 三个目标参数同时索引纯谓词和鼠迭代。两类下降列逐点保留坐标，
原始临界列与程序壳的序型列均以整条序列作为一个参数。 -/
set_predicate Dj_reserve_d / dj_reserve_m (ω μ τ R N A j O) in M using l :=
  ⟪∃ F G, Dj_gap_reserve_d(ω,μ,τ,R,N,j,F) ∧ Dj_mouse_reserve_d(ω,τ,R,N,A,j,G) ∧
    F ⊆ O ∧ G ⊆ O ∧ (∀ f, Dj_critical_line_d(ω,τ,R,j,f) → f ∈ O) ∧
    (∀ f, Dj_projected_line_d(ω,τ,R,N,j,f) → f ∈ O)⟫

set_predicate Dj_gap_batch_d / dj_gap_batch_m (ω μ P Y) in M using l :=
  ⟪∀ A j, Lr_inverse_d(P,A,j) → ∀ τ ∈ P, ∀ R ∈ P, ∀ N ∈ P,
    ∃ O, Dj_reserve_d(ω,μ,τ,R,N,A,j,O) ∧ O ⊆ Y⟫

private set_predicate Dj_gap_task_d / dj_gap_task_m (O z j A μ ω ν) bound in M using l,l.1,(kp_pair_l l) :=
  ⟪∃ τ R N t, kpair0_sat_l(z,τ,t) ∧ kpair0_sat_l(t,R,N) ∧
    Dj_reserve_d(ω,μ,τ,R,N,A,j,O) ∧ Formula.satisfies_cardinalLessOrEqual_iff(O,ν)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tr : M.TransitiveSet W) (pw : M.MemberSubset P W)

include tr pw in
/-- 所有目标坐标都属于某个像中的集合，故仍在承载层内。 -/
theoremₛ Dj_gap_reserve_d.inside_l {l : M.Models KP} (inv : Lr_inverse_d l P A j)
    (res : Dj_gap_reserve_d l ω μ τ R N j O) : M.MemberSubset O W := by
  intro s so
  have scan := res.resolve_right fun skip => skip.2 s so
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,r,w,cut,bad⟩ := scan
  obtain_dep ⟨D,_,raw,fn,_,pts⟩ := dj_gap_bad_iff_l.mp bad
  obtain_dep ⟨i,_,p,f,ip,tag⟩ := (pts s).mp so
  obtain_dep ⟨x,px⟩ := (raw.domain p).mp (fn.bound_l ip).2
  have hp := inv.2.1.1.output_mem_of_pairMember ((cut.2 _ _).mp x.move).2
  exact (kpair_injective_l M px tag).2 ▸ tr x.image (pw x.image hp) x.pt x.index

variable (hw : M.IsOmega ω)
  (lines : ∀ ⦃τ f⦄, M.mem τ W → Fn0_d ω τ f → M.mem f W)

variable (inf : M.IsInfiniteCardinal I ω ν) (small : M.CardinalLessOrEqual I P ν)
include tr pw hw lines inf small

theoremₛ dj_reserve_l (inv : Lr_inverse_d k P A j) (tp : M.mem τ P) (μ R N : M.Domain) :
    ∃ O, Dj_reserve_d k ω μ τ R N A j O ∧ M.MemberSubset O W ∧ M.CardinalLessOrEqual I O ν := by
  obtain_dep ⟨F,rel,fs⟩ := dj_gap_reserve_l Z hw μ τ R N j
  obtain_dep ⟨G,mouse,gs⟩ := dj_mouse_reserve_l Z hw τ R N A j
  obtainₛ H,un := ⟪F ∪ G⟫
  obtain_dep ⟨_,fi⟩ := ZF.infinite_union_two_l I Z hw
    (show M.IsInfiniteCardinal I ω ω from ⟨ZF.omega_cardinal_l I Z hw,
      ZF.exists_inclusionInjection Z I (fun _ h => h)⟩) fs gs un
  obtain_dep ⟨_,wv⟩ := inf.2
  obtain_dep ⟨D,read,dw,ds⟩ := dj_projected_reserve_l C hw inv inf small (τ := τ) (W := W)
    (fun _ => lines (pw τ tp)) R N
  obtainₛ E,both := ⟪H ∪ D⟫
  have es := ZF.infinite_union_two_l I Z hw inf (ZF.exists_compositionInjection Z I fi wv) ds both
  have ew : M.MemberSubset E W := by
    intro x xe
    rcases (both x).mp xe with xh | xd
    · exact ((un x).mp xh).elim (rel.inside_l tr pw inv x) (mouse.inside_l tr pw inv x)
    · exact dw x xd
  have left y hy := (both y).mpr (.inl ((un y).mpr (.inl hy)))
  have right y hy := (both y).mpr (.inl ((un y).mpr (.inr hy)))
  have seqs f h := (both f).mpr (.inr ((read f).mpr h))
  by_cases h : ∃ f, Dj_critical_line_d k ω τ R j f
  · obtain_dep ⟨f,seq⟩ := h
    obtainₛ O,put := ⟪E ∪ {f}⟫
    have keep y hy := (put y).mpr (.inl hy)
    exact ⟨O,⟨F,G,rel,mouse,fun y hy => keep y (left y hy),fun y hy => keep y (right y hy),
      (fun g oth => (put g).mpr (.inr (oth.unique_l C hw inv.2.1 seq))),fun g hg => keep g (seqs g hg)⟩,
      fun y hy => ((put y).mp hy).elim (ew y) (fun eq => eq.symm ▸ lines (pw τ tp) seq.1),
      ZF.infinite_insert_l I Z hw inf es put⟩
  · exact ⟨E,⟨F,G,rel,mouse,left,right,(fun f seq => (h ⟨f,seq⟩).elim),seqs⟩,ew,es⟩

theoremₛ dj_gap_batch_l (μ : M.Domain) :
    ∃ Y, M.MemberSubset Y W ∧ M.CardinalLessOrEqual I Y ν ∧ Dj_gap_batch_d k ω μ P Y := by
  by_cases some : ∃ A j, Lr_inverse_d k P A j
  · obtain_dep ⟨A,j,inv⟩ := some
    obtainₛ Q,sq := ⟪P × P⟫ using I
    obtainₛ B,prod := ⟪P × Q⟫ using I
    have sm := ZF.infinite_product_l I Z hw inf small (ZF.infinite_product_l I Z hw inf small small sq) prod
    obtainₛ V,pow := ⟪𝒫(W)⟫
    let φ : BinarySchema 5 := ⟨closedₛ dj_gap_task_m⟩
    let ρ : Env M 5 := ⟨fun i => [j,A,μ,ω,ν].get i,fun _ => W⟩
    have sat z O : φ.denote ρ z O ↔ Dj_gap_task_d k O z j A μ ω ν := readₛ dj_gap_task_sat_l k _
    obtain_dep ⟨f,fn,pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := B) (Y := V) (by
      intro z zb
      obtain_dep ⟨τ,tp,t,tq,zt⟩ := (prod z).mp zb
      obtain_dep ⟨R,_,N,_,rn⟩ := (sq t).mp tq
      obtain_dep ⟨O,res,sub,low⟩ := dj_reserve_l C tr pw hw lines inf small inv tp μ R N
      exact ⟨O,(pow O).mpr sub,(sat z O).mpr ⟨τ,R,N,t,zt,rn,res,low⟩⟩)
    obtainₛ L,ran := ⟪ranₛ(f)⟫ via Z, fn
    obtainₛ Y,un := ⟪⋃ L⟫
    have yw : M.MemberSubset Y W := by
      intro y yy
      obtain_dep ⟨O,ol,yo⟩ := (un y).mp yy
      obtain_dep ⟨_,zo⟩ := (ran O).mp ol
      exact (pow O).mp (fn.output_mem_of_pairMember zo) y yo
    have ym := ZFC.infinite_union_l I C hw inf (ZF.range_size_l I Z inf.1.1 sm fn ran) un (by
      intro O ol
      obtain_dep ⟨z,zo⟩ := (ran O).mp ol
      obtain_dep ⟨_,_,_,_,_,_,_,size⟩ := (sat z O).mp (pick z O zo)
      exact size)
    refine ⟨Y,yw,ym,?_⟩
    intro A' j' inv' τ tp R rp N np
    obtain ⟨rfl,rfl⟩ := inv.unique_l Z inv'
    obtain_dep ⟨t,rn⟩ := I.total R N
    obtain_dep ⟨z,zt⟩ := I.total τ t
    have zb := (prod z).mpr ⟨τ,tp,t,(sq t).mpr ⟨R,rp,N,np,rn⟩,zt⟩
    obtain_dep ⟨O,_,zo⟩ := fn.2.2 z zb
    obtain_dep ⟨_,_,_,_,tag,tag',res,_⟩ := (sat z O).mp (pick z O zo)
    obtain ⟨rfl,rfl⟩ := I.injective zt tag
    obtain ⟨rfl,rfl⟩ := I.injective rn tag'
    exact ⟨O,res,fun x xo => (un x).mpr ⟨O,(ran O).mpr ⟨z,zo⟩,xo⟩⟩
  · exact ⟨P,pw,small,fun A j h => (some ⟨A,j,h⟩).elim⟩

end YesMetaZFC.SetTheory.InnerModel
