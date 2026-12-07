import YesMetaZFC.SetTheory.Pmax.Iteration.RelationRecode
import YesMetaZFC.SetTheory.Filter.OntoProjection

/-! # 原理想泛型的迹沿满坐标图保留 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "kp" => ZF.modelsKP Z

/-- 源模型换码与满坐标变换一起作用于原滤子。每个新容许集与原容许集按逆像比较。 -/
theorem il_trace_recode_l {X R Y S π D E t u b P V H H' : M.Domain}
    (pi : M.IsSetBijectionFromTo I π X Y)
    (mem : ∀ x a y c, Rd_entry_d x y π → Rd_entry_d a c π → (Rd_entry_d x a R ↔ Rd_entry_d y c S))
    (ft : Fn0_d E X t) (fu : Fn0_d D Y u) (fb : Fn0_d E D b)
    (onto : ∀ x, M.mem x D → ∃ s, Rd_entry_d s x b)
    (chart : ∀ s x d y, Rd_entry_d s x t → Rd_entry_d s d b → Rd_entry_d d y u → Rd_entry_d x y π)
    (inX : M.MemberSubset H X) (inY : M.MemberSubset H' Y)
    (paired : ∀ a c, Rd_entry_d a c π → (M.mem a H ↔ M.mem c H'))
    (src : Rt_source_d I X R E t P)
    (trace : ∀ A, M.mem A V ↔ ∃ b, M.mem b H ∧ Rt_trace_d I E t R b A)
    (old : Rel_ultra_d E P V) :
    ∃ Q W, Rt_source_d I Y S D u Q ∧ Rel_ultra_d D Q W ∧
      (∀ B, M.mem B W ↔ ∃ c, M.mem c H' ∧ Rt_trace_d I D u S c B) ∧ Il_filter_recode_d b V W := by
  obtain_dep ⟨Q,new⟩ := rt_source_exists_l I Z Y S D u
  obtain_dep ⟨W,trace'⟩ := rt_source_exists_l I Z H' S D u
  have bounds B (BQ : M.mem B Q) : M.MemberSubset B D := by
    obtain_dep ⟨_,_,tr⟩ := (new B).mp BQ
    exact fun x h => ((tr x).mp h).1
  have incl : M.MemberSubset W Q := fun B BW => (new B).mpr (by
    obtain_dep ⟨b,bH,tr⟩ := (trace' B).mp BW
    exact ⟨b,inY b bH,tr⟩)
  have pull {a c A B} (ac : Rd_entry_d a c π) (tr : Rt_trace_d I E t R a A) (tr' : Rt_trace_d I D u S c B) :
      Pull_d E b B A := by
    have v {s d} (sd : Rd_entry_d s d b) : M.mem s A ↔ M.mem d B := by
      obtain_dep ⟨x,_,sx⟩ := ft.2.1 s (fb.bound_l sd).1
      obtain_dep ⟨y,_,dy⟩ := fu.2.1 d (fb.bound_l sd).2
      exact (tr.value_l I (fn0_function_l kp ft) sx).trans
        ((mem x a y c (chart s x d y sx sd dy) ac).trans (tr'.value_l I (fn0_function_l kp fu) dy).symm)
    intro s
    refine ⟨fun sa => ?_,fun ⟨_,x,xb,sx⟩ => (v sx).mpr xb⟩
    have se := ((tr s).mp sa).1
    obtain_dep ⟨x,_,sx⟩ := fb.2.1 s se
    exact ⟨se,x,(v sx).mp sa,sx⟩
  have images A (AP : M.mem A P) : ∃ B, M.mem B Q ∧ Pull_d E b B A := by
    obtain_dep ⟨a,aX,tr⟩ := (src A).mp AP
    obtain_dep ⟨c,cY,ac⟩ := pi.1.1.2.2 a aX
    obtain_dep ⟨B,tr'⟩ := rt_trace_exists_l I Z D u S c
    exact ⟨B,(new B).mpr ⟨c,cY,tr'⟩,pull ac tr tr'⟩
  have preimages B (BQ : M.mem B Q) : ∃ A, M.mem A P ∧ Pull_d E b B A := by
    obtain_dep ⟨c,cY,tr'⟩ := (new B).mp BQ
    obtain_dep ⟨a,aX,ac⟩ := pi.2 c cY
    obtain_dep ⟨A,tr⟩ := rt_trace_exists_l I Z E t R a
    exact ⟨A,(src A).mpr ⟨a,aX,tr⟩,pull ac tr tr'⟩
  have law B A (BQ : M.mem B Q) (pb : Pull_d E b B A) : M.mem B W ↔ M.mem A V := by
    constructor
    · intro BW
      obtain_dep ⟨c,cH,tr'⟩ := (trace' B).mp BW
      obtain_dep ⟨a,_,ac⟩ := pi.2 c (inY c cH)
      obtain_dep ⟨A',tr⟩ := rt_trace_exists_l I Z E t R a
      have pr := pull ac tr tr'
      have eq := Z.1.eq_of_same_members A' A (fun s => (pr s).trans (pb s).symm)
      exact eq ▸ (trace A').mpr ⟨a,(paired a c ac).mpr cH,tr⟩
    · intro AV
      obtain_dep ⟨a,aH,tr⟩ := (trace A).mp AV
      obtain_dep ⟨c,_,ac⟩ := pi.1.1.2.2 a (inX a aH)
      obtain_dep ⟨B',tr'⟩ := rt_trace_exists_l I Z D u S c
      have pr := pull ac tr tr'
      have BW := (trace' B').mpr ⟨c,(paired a c ac).mp aH,tr'⟩
      have eq := Z.1.eq_of_same_members B' B (fun x => by
        by_cases xD : M.mem x D
        · obtain_dep ⟨s,sx⟩ := onto x xD
          exact (pr.value_l fb sx).symm.trans (pb.value_l fb sx)
        · exact iff_of_false (fun h => xD (bounds B' (incl B' BW) x h)) (fun h => xD (bounds B BQ x h)))
      exact eq ▸ BW
  refine_pack ⟨Q,W,new,rel_ultra_pull_onto_l Z.1 fb onto bounds images preimages incl law old,trace',?_,?_⟩
  · intro A AV
    obtain_dep ⟨B,BQ,p⟩ := images A (old.admissible A AV)
    exact ⟨B,(law B A BQ p).mpr AV,fun s x sx => p.value_l fb sx⟩
  · intro B BW
    obtain_dep ⟨A,_,p⟩ := preimages B (incl B BW)
    exact ⟨A,(law B A (incl B BW) p).mp BW,fun s x sx => p.value_l fb sx⟩

end YesMetaZFC.SetTheory.Pmax
