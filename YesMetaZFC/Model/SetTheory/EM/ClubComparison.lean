import YesMetaZFC.Model.SetTheory.EM.BlueprintComparison
import YesMetaZFC.SetTheory.Ideal.ClubIntersection
import YesMetaZFC.SetTheory.Card.Cofinality.OrderType
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalMeasureTail

/-! # 在同一个相对构造层中比较两份 club 蓝图 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Ideal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 共同评价模型中的两个实际 club 给出同一个有限元组解释，故两份实际蓝图逐码相等。 -/
theorem bp_common_club_eq_l (hZF : M.Models ZF)
    {ω κ c X B u C Q S P T J A F H K D E : M.Domain}
    (hω : M.IsOmega ω) (above : M.mem ω κ) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP hZF)) κ)
    (family : Mc_family_d (ZF.modelsKP hZF) ω κ c X B u C Q S P T J A F)
    (clubH : Oc_club_d κ H) (clubK : Oc_club_d κ K)
    (bpH : Bp_set_d (kp_pair_l (ZF.modelsKP hZF)) ω c X B u H J D)
    (bpK : Bp_set_d (kp_pair_l (ZF.modelsKP hZF)) ω c X B u K J E)
    (indH : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP hZF)) ω c X B u H)
    (indK : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP hZF)) ω c X B u K) : D = E := by
  let z := ZF.modelsKP hZF
  let I := kp_pair_l z
  obtain_dep ⟨L,club,read⟩ := oc_inter_club_l I hZF hω above reg clubH clubK
  have lim := reg.isLimitOrdinal
  have cofinal : M.IsCofinalSubset L κ := ⟨lim,club.1.1,fun x => ⟨club.2 x,fun ⟨a,ha,xa⟩ =>
    lim.1.transitive a (club.1.1 a ha) x xa⟩⟩
  obtain_dep ⟨R,θ,relation,order,type⟩ := ZF.exists_membershipWellOrderType_of_subsetOrdinal hZF I lim.1 club.1.1
  have ordθ := type.isOrdinal hZF I order
  have θlong : M.MemberSubset ω θ := by
    rcases cofinal.cofinality_le_orderType hZF I relation order type reg with eq | hκθ
    · exact eq ▸ lim.1.transitive ω above
    · exact fun x hx => ordθ.transitive κ hκθ x (lim.1.transitive ω above x hx)
  obtain_dep ⟨c₀,collapse,range⟩ := type
  have cf : M.IsSetFunctionFromTo I c₀ L θ := ⟨collapse.1,collapse.2.1,fun x hx =>
    ((collapse.2.1 x).mp hx).imp fun y xy => ⟨(range y).mpr ⟨x,xy⟩,xy⟩⟩
  have bij : M.IsSetBijectionFromTo I c₀ L θ := ⟨⟨cf,collapse.isSetInjective hZF I order⟩,
    fun y hy => ((range y).mp hy).imp fun x xy => ⟨cf.input_mem_of_pairMember xy,xy⟩⟩
  obtain_dep ⟨e,eb,inverse⟩ := ZF.exists_inverseBijectionWithPairs hZF I bij
  have inc : M.IsIncreasingOrdinalSequence I e θ :=
    ⟨⟨⟨ordθ,eb.1.1.1,eb.1.1.2.1⟩,fun _ _ x hx => lim.1.mem (club.1.1 x (eb.1.1.output_mem_of_pairMember hx))⟩,
     fun i _ j _ ij x y ix jy => ((relation x y).mp
       ((collapse.relation_iff_mem hZF I order ((inverse i x).mp ix) ((inverse j y).mp jy)).mpr ij)).2.2⟩
  obtain_dep ⟨W,f,_,sub,_,fb,fi⟩ := bp_initial_exists_l I hZF (hω.isOrdinal z) θlong eb.1.1 inc
  exact bp_common_sequence_eq_l hZF hω family bpH bpK indH indK fb.1.1 fi
    (fun x hx => ((read x).mp (sub x hx)).1) (fun x hx => ((read x).mp (sub x hx)).2)

/-- 同一极限序数内的真实连续递增枚举，其实际值域闭且无界。 -/
theorem oc_enum_club_l (z : M.Models ZF) {κ C f : M.Domain} (lim : M.IsLimitOrdinal κ)
    (sub : M.MemberSubset C κ)
    (enum : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP z)) f κ C)
    (normal : M.IsNormalOrdinalSequence (kp_pair_l (ZF.modelsKP z)) f κ) :
    Oc_club_d κ C := by
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  have inc {i j x y : M.Domain} (ij : M.mem i j) (ix : Rd_entry_d i x f) (jy : Rd_entry_d j y f) :
      M.mem x y := normal.1.2 i (enum.1.1.input_mem_of_pairMember ix) j (enum.1.1.input_mem_of_pairMember jy) ij x y ix jy
  have noDrop := nm_no_drop_l I z lim.1 enum.1.1 (fun _ _ _ _ => inc)
  have cofinal : Oc_unbounded_d κ C := by
    intro α hα
    obtain_dep ⟨i,hi,αi⟩ := lim.2.2 α hα
    obtain_dep ⟨x,hx,ix⟩ := enum.1.1.2.2 i hi
    rcases lim.1.wellOrder.linear.compare i hi x (sub x hx) with eq | lt | gt
    · exact ⟨x,hx,z.1.eq_of_same_members i x eq ▸ αi⟩
    · exact ⟨x,hx,(lim.1.mem (sub x hx)).transitive i lt α αi⟩
    · exact (noDrop i x ix gt).elim
  refine ⟨⟨sub,?_⟩,cofinal⟩
  intro α hα acc
  let σ : Env M 2 := ⟨fun i => [f,α].get i,fun _ => α⟩
  let φ : UnarySchema 2 := { code := closedₛ .existsE (.conj (rd_entry0_m (.bound 1) .newest (.bound 2))
    (.neg (.mem .newest (.bound 3)))) }
  have sat i : φ.denote σ i ↔ ∃ x, Rd_entry_d i x f ∧ ¬ M.mem x α := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l z.1,Formula.satisfies_neg_iff,Formula.satisfies_mem_iff]
    rfl
  obtain_dep ⟨x,hx,αx⟩ := cofinal α hα
  obtain_dep ⟨j,hj,jx⟩ := enum.2 x hx
  obtain_dep ⟨i,hi,hit,before⟩ := ZF.ordinal_min_l z φ σ (lim.1.mem hj)
    ((sat j).mpr ⟨x,jx,fun h => KP.mem_irrefl_d k α ((lim.1.mem hα).transitive x h α αx)⟩)
  obtain_dep ⟨y,iy,nyα⟩ := (sat i).mp hit
  have hiκ := enum.1.1.input_mem_of_pairMember iy
  have yC := enum.1.1.output_mem_of_pairMember iy
  rcases lim.1.wellOrder.linear.compare α hα y (sub y yC) with eq | lt | gt
  · exact z.1.eq_of_same_members α y eq ▸ yC
  · have index {j x : M.Domain} (jx : Rd_entry_d j x f) (xy : M.mem x y) : M.mem j i := by
      have jκ := enum.1.1.input_mem_of_pairMember jx
      rcases lim.1.wellOrder.linear.compare j jκ i hiκ with eq | h | h
      · have eq' := enum.1.1.1.2 i x y (z.1.eq_of_same_members j i eq ▸ jx) iy
        exact (KP.mem_irrefl_d k y (eq' ▸ xy)).elim
      · exact h
      · exact (KP.mem_irrefl_d k y ((lim.1.mem (sub y yC)).transitive x xy y (inc h iy jx))).elim
    have hiLim : M.IsLimitOrdinal i := by
      refine ⟨hi,?_,?_⟩
      · obtain_dep ⟨x,xα,xC⟩ := acc.1
        obtain_dep ⟨j,_,jx⟩ := enum.2 x xC
        exact ⟨j,index jx ((lim.1.mem (sub y yC)).transitive α lt x xα)⟩
      · intro j hj
        obtain_dep ⟨x,xC,jx⟩ := enum.1.1.2.2 j (lim.1.transitive i hiκ j hj)
        have xα : M.mem x α := Classical.byContradiction fun hx => before j hj ((sat j).mpr ⟨x,jx,hx⟩)
        obtain_dep ⟨v,vα,xv,vC⟩ := acc.2 x xα
        obtain_dep ⟨l,lκ,lv⟩ := enum.2 v vC
        have li : M.mem l i := index lv ((lim.1.mem (sub y yC)).transitive α lt v vα)
        refine ⟨l,li,?_⟩
        rcases lim.1.wellOrder.linear.compare j (lim.1.transitive i hiκ j hj) l lκ with eq | h | h
        · have eq' := enum.1.1.1.2 l x v (z.1.eq_of_same_members j l eq ▸ jx) lv
          exact (KP.mem_irrefl_d k v (eq' ▸ xv)).elim
        · exact h
        · exact (KP.mem_irrefl_d k x ((lim.1.mem (sub x xC)).transitive v (inc h lv jx) x xv)).elim
    obtain_dep ⟨r,A,cut,range,union⟩ := normal.2.2 i hiκ y ⟨hiLim,iy⟩
    obtain_dep ⟨v,hv,αv⟩ := (union α).mp lt
    obtain ⟨j,jv⟩ := (range v).mp hv
    obtain ⟨ji,jv⟩ := (cut.2 j v).mp jv
    exact (before j ji ((sat j).mpr ⟨v,jv,fun vα =>
      KP.mem_irrefl_d k α ((lim.1.mem hα).transitive v vα α αv)⟩)).elim
  · exact (nyα gt).elim

/-- 两份实际蓝图一经获得同高度的连续枚举，其 club 由这些枚举的值域推出。 -/
theorem bp_normal_enum_eq_l (z : M.Models ZF)
    {ω κ c X B u C Q S P T J A F H K D E f g : M.Domain}
    (hw : M.IsOmega ω) (above : M.mem ω κ) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP z)) κ)
    (family : Mc_family_d (ZF.modelsKP z) ω κ c X B u C Q S P T J A F)
    (subH : M.MemberSubset H κ) (subK : M.MemberSubset K κ)
    (enumH : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP z)) f κ H)
    (enumK : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP z)) g κ K)
    (normH : M.IsNormalOrdinalSequence (kp_pair_l (ZF.modelsKP z)) f κ)
    (normK : M.IsNormalOrdinalSequence (kp_pair_l (ZF.modelsKP z)) g κ)
    (bpH : Bp_set_d (kp_pair_l (ZF.modelsKP z)) ω c X B u H J D)
    (bpK : Bp_set_d (kp_pair_l (ZF.modelsKP z)) ω c X B u K J E)
    (indH : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP z)) ω c X B u H)
    (indK : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP z)) ω c X B u K) :
    Oc_club_d κ H ∧ Oc_club_d κ K ∧ D = E := by
  have clH := oc_enum_club_l z reg.isLimitOrdinal subH enumH normH
  have clK := oc_enum_club_l z reg.isLimitOrdinal subK enumK normK
  exact ⟨clH,clK,bp_common_club_eq_l z hw above reg family clH clK bpH bpK indH indK⟩

end YesMetaZFC.SetTheory.Internal
