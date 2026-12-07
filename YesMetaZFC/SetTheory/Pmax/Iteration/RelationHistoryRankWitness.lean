import YesMetaZFC.SetTheory.Pmax.Iteration.RelationRankCoordinates
import YesMetaZFC.SetTheory.Descriptive.Analytic.NumericWitness
import YesMetaZFC.SetTheory.Descriptive.Analytic.WeakWordPath

/-! # 固定秩域的全长数字列 -/
namespace YesMetaZFC.SetTheory.Pmax
open InnerModel Descriptive
universe u
variable {M : Structure.{u}}

/-- 数字秩可补成全长表。在原载体上逐点检查值域，并核对每条原边上的秩下降。
    反向在原载体上分离限制，恢复实际有类型的数字秩图。 -/
theorem il_rank_total_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω z D R E S P : M.Domain} (ord : M.IsOrdinal ω) (zw : M.mem z ω)
    (dw : M.MemberSubset D ω) (ew : M.MemberSubset E ω)
    (square : ∀ p, M.mem p P ↔ ∃ x, M.mem x ω ∧ ∃ y, M.mem y ω ∧ KPair_d M p x y) :
    (∃ F, Il_rank_num_d D R E S F) ↔ ∃ G, Fn0_d ω ω G ∧
      (∀ x a, M.mem x D → Rd_entry_d x a G → M.mem a E) ∧
      ∀ x y a b, M.mem x D → M.mem y D → Rd_entry_d x y R →
        Rd_entry_d x a G → Rd_entry_d y b G → Rd_entry_d a b S := by
  constructor
  · rintro ⟨F,rank⟩
    obtain_dep ⟨G,fn,select⟩ := an_witness_l ext sep pair ord zw square (R := F)
    have value x a (xD : M.mem x D) (xa : Rd_entry_d x a G) : Rd_entry_d x a F := by
      obtain_dep ⟨b,bE,xb⟩ := rank.1.2.1 x xD
      exact select x a xa ⟨b,ew b bE,xb⟩
    refine ⟨G,fn,fun x a xD xa => (rank.1.bound_l (value x a xD xa)).2,?_⟩
    intro x y a b xD yD xy xa yb
    have xa' := value x a xD xa
    have yb' := value y b yD yb
    exact rank.2 x xD y yD a (rank.1.bound_l xa').2 b (rank.1.bound_l yb').2 xy xa' yb'
  · rintro ⟨G,fn,inside,down⟩
    obtain_dep ⟨F,ff,sub⟩ := aw_prefix_l ext sep fn dw
    have value x a : Rd_entry_d x a F → Rd_entry_d x a G :=
      fun ⟨p,c,h⟩ => ⟨p,c,sub p h⟩
    refine ⟨F,ff.retarget_l (fun x a h => inside x a (ff.bound_l h).1 (value x a h)),?_⟩
    intro x xD y yD a _ b _ xy xa yb
    exact down x y a b xD yD xy (value x a xa) (value y b yb)

end YesMetaZFC.SetTheory.Pmax
