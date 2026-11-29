import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryAnchorWitness
import YesMetaZFC.SetTheory.Descriptive.Analytic.WeakWordPath

/-! # 固定参数匹配及覆盖证人的全长数字列 -/
namespace YesMetaZFC.SetTheory.Pmax
open InnerModel Descriptive
universe u
variable {M : Structure.{u}}

def Il_anchor_check_d (E S D R F G : M.Domain) : Prop :=
  (∀ i x, M.mem i E → Rd_entry_d i x F → M.mem x D) ∧
  (∀ i j x y, M.mem i E → M.mem j E → Rd_entry_d i x F → Rd_entry_d j y F →
    Rd_entry_d j i S → Rd_entry_d y x R) ∧
  ∀ i x y p j, M.mem i E → Rd_entry_d i x F → M.mem y D → Rd_entry_d y x R →
    KPair_d M p i y → Rd_entry_d p j G → M.mem j E ∧ Rd_entry_d j i S ∧ Rd_entry_d j y F

/-- 在固定参数编号以外补缺省值。反向在原域上分离函数限制，并恢复实际匹配图。 -/
theorem il_anchor_total_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω z E S D R P Q : M.Domain} (ord : M.IsOrdinal ω) (zw : M.mem z ω)
    (ew : M.MemberSubset E ω) (dw : M.MemberSubset D ω)
    (square : ∀ p, M.mem p P ↔ ∃ x, M.mem x ω ∧ ∃ y, M.mem y ω ∧ KPair_d M p x y)
    (cube : ∀ q, M.mem q Q ↔ ∃ p, M.mem p P ∧ ∃ i, M.mem i ω ∧ KPair_d M q p i) :
    (∀ H, Il_anchor0_d E S D R H →
      ∃ F G, Fn0_d ω ω F ∧ Fn0_d P ω G ∧ Il_anchor_check_d E S D R F G ∧
        ∀ i x, M.mem i E → (Rd_entry_d i x F ↔ Rd_entry_d i x H)) ∧
    (∀ F G, Fn0_d ω ω F → Fn0_d P ω G → Il_anchor_check_d E S D R F G →
      ∃ H, Il_anchor0_d E S D R H ∧ ∀ i x, M.mem i E → (Rd_entry_d i x F ↔ Rd_entry_d i x H)) := by
  constructor
  · intro H h
    obtain ⟨typed,forward,G,g,back⟩ := (il_anchor_witness_l ext sep pair ord zw ew dw square cube).mp h
    obtain ⟨F,f,select⟩ := an_witness_l ext sep pair ord zw square (R := H)
    have value i x (iE : M.mem i E) : Rd_entry_d i x F ↔ Rd_entry_d i x H := by
      have to y (iy : Rd_entry_d i y F) : Rd_entry_d i y H := by
        obtain ⟨a,aD,ia⟩ := typed.2.1 i iE
        exact select i y iy ⟨a,dw a aD,ia⟩
      refine ⟨to x,fun ix => ?_⟩
      obtain ⟨a,aw,ia⟩ := f.2.1 i (ew i iE)
      have e := typed.2.2 i iE a (typed.bound_l (to a ia)).2 x (typed.bound_l ix).2 (to a ia) ix
      exact e ▸ ia
    refine ⟨F,G,f,g,⟨fun i x iE ix => (typed.bound_l ((value i x iE).mp ix)).2,?_,?_⟩,value⟩
    · exact fun i j x y iE jE ix jy => forward i j x y ((value i x iE).mp ix) ((value j y jE).mp jy)
    · intro i x y p j iE ix yD yx c pj
      obtain ⟨jE,ji,jy⟩ := back i x y p j ((value i x iE).mp ix) yD yx c pj
      exact ⟨jE,ji,(value j y jE).mpr jy⟩
  · rintro F G f g ⟨range,forward,back⟩
    obtain ⟨H,h,sub⟩ := aw_prefix_l ext sep f ew
    have to i x : Rd_entry_d i x H → Rd_entry_d i x F :=
      fun ⟨p,c,hp⟩ => ⟨p,c,sub p hp⟩
    have pull i x (iE : M.mem i E) (ix : Rd_entry_d i x F) : Rd_entry_d i x H := by
      obtain ⟨a,aw,ia⟩ := h.2.1 i iE
      have eq := f.2.2 i (ew i iE) a aw x (f.bound_l ix).2 (to i a ia) ix
      exact eq ▸ ia
    refine ⟨H,(il_anchor_witness_l ext sep pair ord zw ew dw square cube).mpr
      ⟨h.retarget_l (fun i x ix => range i x (h.bound_l ix).1 (to i x ix)),?_,G,g,?_⟩,
      fun i x iE => ⟨pull i x iE,to i x⟩⟩
    · intro i j x y ix jy ji
      exact forward i j x y (h.bound_l ix).1 (h.bound_l jy).1 (to i x ix) (to j y jy) ji
    · intro i x y p j ix yD yx c pj
      obtain ⟨jE,ji,jy⟩ := back i x y p j (h.bound_l ix).1 (to i x ix) yD yx c pj
      exact ⟨jE,ji,pull j y jE jy⟩

end YesMetaZFC.SetTheory.Pmax
