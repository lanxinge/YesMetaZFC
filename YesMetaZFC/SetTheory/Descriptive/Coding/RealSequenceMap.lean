import YesMetaZFC.SetTheory.Descriptive.Coding.RealSequence
import YesMetaZFC.SetTheory.Descriptive.Coding.SequenceCons

/-! # 固定尾列的规范实参数编码函数 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

/-- 固定参数尾列后的规范载荷函数。输入与输出使用同一个前缀长度。 -/
structure Rs_cons_map_d (I : kpair_convention_l.Interpretation M) (ω B o t f : M.Domain) : Prop where
  function : M.IsSetFunctionFromTo I f B B
  read : ∀ x b, Rd_entry_d x b f ↔ M.mem x B ∧ ∃ q, Cons_d I o x t q ∧ Rs_pack_d I ω q b
  same_length : ∀ x y b c, Rd_entry_d x b f → Rd_entry_d y c f → ∀ d, M.mem d ω →
    (∀ i, M.mem i d → ∀ v, Rd_entry_d i v x ↔ Rd_entry_d i v y) →
    ∀ i, M.mem i d → ∀ v, Rd_entry_d i v b ↔ Rd_entry_d i v c

/-- 用有限首项拼接及规范二值编码在原实数域中分离出函数图。 -/
theoremₛ rs_cons_map_l (z : M.Models ZF) {ω B o n t}
    (space : Baire_d (kp_pair_l (ZF.modelsKP z)) ω B) (empty : ∀ v, ¬ M.mem v o)
    (nw : M.mem n ω) (tail : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) t n B) :
    ∃ f, Rs_cons_map_d (kp_pair_l (ZF.modelsKP z)) ω B o t f := by
  let kp := ZF.modelsKP z
  let I := kp_pair_l kp
  obtainₛ f, fn, read := ⟪x ∈ B ↦ b ∈ B | ∃ q, Cons_d(o, x, t, q) ∧ Rs_pack_d(ω, q, b)⟫ using I
  case total =>
    intro x hx
    obtain_dep ⟨k,q,kw,_,fq,cons⟩ := cons_exists_l I z space.1 empty hx nw tail
    obtain_dep ⟨b,_,pack,_⟩ := rs_pack_exists_l z space kw fq
    exact ⟨b,⟨q,cons,pack⟩⟩
  case unique =>
    intro x _ b c hb hc
    obtain_dep ⟨q,cq,pb⟩ := hb
    obtain_dep ⟨s,cs,pc⟩ := hc
    exact rs_pack_unique_l z (cons_unique_l I z.1 cq cs ▸ pb) pc
  case bound =>
    intro x b _ hb
    obtain_dep ⟨_,_,pack⟩ := hb
    exact (space.2 b).mpr (fn0_function_l kp pack.1.1)
  refine ⟨f,fn,read,?_⟩
  intro x y b c fb fc d dw xy
  obtain_dep ⟨hx,q,cq,pq⟩ := (read x b).mp fb
  obtain_dep ⟨hy,s,cs,ps⟩ := (read y c).mp fc
  obtain_dep ⟨k,q₀,_,ks,fq,cq₀⟩ := cons_exists_l I z space.1 empty hx nw tail
  obtain_dep ⟨l,s₀,_,ls,fs,cs₀⟩ := cons_exists_l I z space.1 empty hy nw tail
  have eq := ks.eq z.1 ls
  subst l
  have qe := cons_unique_l I z.1 cq₀ cq
  have se := cons_unique_l I z.1 cs₀ cs
  subst q₀ s₀
  apply rs_pack_prefix_l z space dw fq fs pq ps
  intro i r s ir is j jd v
  rcases (cq.2 i r).mp ir with ⟨rfl,rfl⟩ | ⟨k,kr,step⟩
  · rcases (cs.2 _ s).mp is with ⟨_,rfl⟩ | ⟨k,_,step⟩
    · balance [xy]
    · exact (empty k step.predecessor_mem).elim
  · have kw := (space.1.isOrdinal kp).transitive n nw k (tail.input_mem_of_pairMember kr)
    have ks := (cs.successor_l I z space.1 empty kw step).mp is
    rw [tail.1.2 k r s kr ks]

end YesMetaZFC.SetTheory.Descriptive
