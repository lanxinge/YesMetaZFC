import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryCheck
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationDescentCheck

/-! # 同一份历史核验指定根序数像以下的下降图 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (kp : M.Models KP) in
set_predicate Il_history_bad0_d / il_history_bad0_m (S ω L C α T Q G z κ J H D W A U B i a b f) in M
    using kp, kp.1 :=
  ⟪Il_history0_d(S,ω,L,C,α,T,Q,G,z,κ,J,H,D,W,A,U,B) ∧ i ∈ α ∧
    ∃ j ∈ S, ∃ c ∈ S, ∃ X ∈ S, ∃ R ∈ S,
    It_map0_d(G,z,i,j) ∧ rd_entry0_sat_l(a,b,j) ∧ rd_entry0_sat_l(i,c,Q) ∧ Smdl0_d(c,X,R) ∧
    Il_descent0_d(ω,X,R,b,f)⟫

theorem il_history_bad0_delta_l {n} (S ω L C α T Q G z κ J H D W A U B i a b f : Term n) :
    (il_history_bad0_m S ω L C α T Q G z κ J H D W A U B i a b f).IsDelta0 := by
  refine .conj (il_history0_delta_l ..) (.conj (.mem _ _) ?_)
  iterate 4 apply Formula.IsDelta0.existsMem
  exact .conj (it_map0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
    (.conj (smdl0_delta_l ..) (il_descent0_delta_l ..))))

variable (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在已检验的历史上，窗口由指定地面元素和原根箭头给定。任何被接受的下降码都属于该窗口。 -/
theorem Il_history0_d.bad_code_l {S ω L C α T Q G z κ J H D W A U B i a b f j c X R : M.Domain}
    (hist : Il_history0_d kp S ω L C α T Q G z κ J H D W A U B)
    (iα : M.mem i α) (ji : It_map_d G z i j) (ab : Rd_entry_d a b j)
    (ic : Rd_entry_d i c Q) (m : Smdl_d I c X R) :
    Il_history_bad0_d kp S ω L C α T Q G z κ J H D W A U B i a b f ↔ Il_descent0_d ω X R b f := by
  have ⟨tr,qS,gS,_,_,_,_,_⟩ := hist
  have fn : Fn0_d α S Q := by
    obtain ⟨_,_,_,_,_,_,diagram,_,_⟩ := hist
    exact diagram.1.2.1
  constructor
  · rintro ⟨_,_,_,_,c',_,X',_,R',_,_,_,ic',m',descent⟩
    have eq := (fn0_function_l kp fn).1.2 i c' c ic' ic
    subst c'
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I ((smdl0_iff_l kp).mp m') m
    exact descent
  · intro descent
    have jS : M.mem j S := by
      obtain ⟨r,_,e⟩ := ji
      exact (rd_entry_transitive_l tr gS e).2
    have cS := (rd_entry_transitive_l tr qS ic).2
    obtain ⟨p,pc,xp⟩ := (kpair_union_l M m.1 X).mpr (.inl rfl)
    obtain ⟨q,qc,rq⟩ := (kpair_union_l M m.1 R).mpr (.inr rfl)
    exact ⟨hist,iα,j,jS,c,cS,X,tr p (tr c cS p pc) X xp,R,tr q (tr c cS q qc) R rq,
      it_map0_iff_l.mpr ji,ab,ic,(smdl0_iff_l kp).mpr m,descent⟩

/-- 对原编码窗口，实际坏子集与同一整条历史上接受的下降档案等价。 -/
theorem Il_history0_d.bad_window_l {S ω L C α T Q G z κ J H D W A U B i a b j c X R : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (hist : Il_history0_d kp S ω L C α T Q G z κ J H D W A U B)
    (iα : M.mem i α) (ji : It_map_d G z i j) (ab : Rd_entry_d a b j)
    (ic : Rd_entry_d i c Q) (m : Smdl_d I c X R) :
    ∃ E, (∀ x, M.mem x E ↔ M.mem x X ∧ Rd_entry_d x b R) ∧
      (¬ Wf_rel_d E R ↔ ∃ f, Il_history_bad0_d kp S ω L C α T Q G z κ J H D W A U B i a b f) := by
  obtain ⟨E,cut,desc⟩ := il_window_descent0_l Z hw dc (X := X) (R := R) (b := b)
  exact ⟨E,cut,desc.trans (exists_congr fun _ => (hist.bad_code_l Z iα ji ab ic m).symm)⟩

end YesMetaZFC.SetTheory.Pmax
