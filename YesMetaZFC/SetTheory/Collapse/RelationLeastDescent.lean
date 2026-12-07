import YesMetaZFC.SetTheory.Collapse.RelationEvaluationExistence
import YesMetaZFC.SetTheory.Collapse.RelationSequence
import YesMetaZFC.SetTheory.KP.OrdinalCore
import YesMetaZFC.SetTheory.KP.Natural

/-! # 有界运算中的实际下降链 -/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

private set_predicate Wld_pick_d / wld_pick_m (Y R ν L b x) in M :=
  ⟪x ∈ Y ∧ rd_entry0_sat_l(x,b,R) ∧ ∃ i ∈ ν, rd_entry0_sat_l(i,x,L) ∧
    ∀ j ∈ i, ∀ c ∈ Y, rd_entry0_sat_l(j,c,L) → ¬ rd_entry0_sat_l(c,b,R)⟫

variable (ext : Extensional M) in
private set_predicate Wld_step_d / wld_step_m (z a Y R ν L ω G n x) in M using ext :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(n,z) ∧ Formula.satisfies_extensionalEq_iff_eq(x,a)) ∨
    (∃ i ∈ ω, KP.succ0_sat_l(n,i) ∧ ∃ b ∈ Y, rd_entry0_sat_l(i,b,G) ∧ Wld_pick_d(Y,R,ν,L,b,x))⟫

/-- 从实际无极小元子集取下降链。每步选原序数枚举中最早的前驱，
    全部有限递归图由原 ω×C 的实际幂集界住。无需收集任意值域或应用依赖选择。 -/
theorem wf_least_descent_l (ext : Extensional M) (sep : Sep_schema_d M)
    (pair : ∀ a b, ∃ c, Pair_d M c a b)
    (union : ∀ F : M.Domain, ∃ G, ∀ p, M.mem p G ↔ ∃ H, M.mem H F ∧ M.mem p H)
    (insert : ∀ F p : M.Domain, ∃ H, ∀ q, M.mem q H ↔ M.mem q F ∨ q = p)
    {ω W C R ν L P Q z : M.Domain}
    (oω : M.IsOrdinal ω) (oz : ∀ x, ¬ M.mem x z)
    (pred : ∀ n, M.mem n ω → n = z ∨ ∃ i, M.mem i ω ∧ M.SuccessorOf n i)
    (ord : ∀ i j, Rd_entry_d i j W ↔ M.mem i ω ∧ M.mem j ω ∧ M.mem i j)
    (oν : M.IsOrdinal ν) (en : Fn0_d ν C L)
    (onto : ∀ x, M.mem x C → ∃ i, M.mem i ν ∧ Rd_entry_d i x L)
    (prod : M.IsCartesianProduct (kpair_interpretation_l M ext pair) P ω C) (power : M.IsPowerSetOf Q P)
    {Y a : M.Domain} (sub : M.MemberSubset Y C) (aY : M.mem a Y)
    (down : ∀ b, M.mem b Y → ∃ x, M.mem x Y ∧ Rd_entry_d x b R) :
    ∃ f, Fn0_d ω Y f ∧ Wf_desc_d R f := by
  let I := kpair_interpretation_l M ext pair
  -- 限制旧矩形和它的实际幂集，可以在整个 Y 上作有界递归。
  let δ : Env M 2 := ⟨Fin.cases ω (fun _ => Y),fun _ => a⟩
  let ψ : UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3) (kpair0_m (.bound 2) (.bound 1) .newest)) }
  have read p : ψ.denote δ p ↔ ∃ i, M.mem i ω ∧ ∃ x, M.mem x Y ∧ KPair_d M p i x := by
    simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,kpair0_sat_l ext]; rfl
  obtain_dep ⟨P',hP'⟩ := sep ψ δ P
  have product : M.IsCartesianProduct I P' ω Y := fun p => (hP' p).trans
    ((and_congr_right fun _ => read p).trans ⟨And.right,fun ⟨i,iw,x,xY,c⟩ =>
      ⟨(prod p).mpr ⟨i,iw,x,sub x xY,c⟩,i,iw,x,xY,c⟩⟩)
  let η : Env M 1 := ⟨fun _ => P',fun _ => P'⟩
  let χ : UnarySchema 1 := {code := closedₛ Formula.subset .newest (.bound 1)}
  obtain_dep ⟨Q',hQ'⟩ := sep χ η Q
  have pow : M.IsPowerSetOf Q' P' := fun H => (hQ' H).trans
    ((and_congr_right fun _ => readₛ Formula.satisfies_subset_iff (η.push H) .newest (.bound 1)).trans
      ⟨And.right,fun h => ⟨(power H).mpr (fun p hp => ((hP' p).mp (h p hp)).1),h⟩⟩)
  -- 每个值的选取只依赖给定前驱以及同一张旧枚举。
  have pick b (bY : M.mem b Y) : ∃ x, Wld_pick_d Y R ν L b x := by
    let ρ : Env M 4 := ⟨fun i => [Y,R,L,b].get i,fun _ => b⟩
    let ψ : UnarySchema 4 := {
      code := closedₛ Formula.existsMem (.bound 1) (.conj (rd_entry0_m (.bound 1) .newest (.bound 4))
        (rd_entry0_m .newest (.bound 5) (.bound 3))) }
    have sat i : ψ.denote ρ i ↔ ∃ x, M.mem x Y ∧ Rd_entry_d i x L ∧ Rd_entry_d x b R := by
      simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l ext]; rfl
    obtain_dep ⟨D,hD⟩ := sep ψ ρ ν
    have d i : M.mem i D ↔ M.mem i ν ∧ ∃ x, M.mem x Y ∧ Rd_entry_d i x L ∧ Rd_entry_d x b R :=
      (hD i).trans (and_congr_right fun _ => sat i)
    obtain_dep ⟨x,xY,xb⟩ := down b bY
    obtain_dep ⟨i,iv,ix⟩ := onto x (sub x xY)
    obtain_dep ⟨j,jD,min⟩ := oν.wellOrder.least D (fun k hk => ((d k).mp hk).1) ⟨i,(d i).mpr ⟨iv,x,xY,ix,xb⟩⟩
    obtain_dep ⟨jv,y,yY,jy,yb⟩ := (d j).mp jD
    refine_pack ⟨y,yY,yb,j,jv,jy,fun k kj c cY kc cb => ?_⟩
    have kv := oν.transitive j jv k kj
    rcases min k ((d k).mpr ⟨kv,c,cY,kc,cb⟩) with eq | jk
    · exact oν.wellOrder.linear.irrefl j jv (ext.eq_of_same_members j k eq ▸ kj)
    · exact oν.wellOrder.linear.irrefl j jv (oν.wellOrder.linear.trans j jv k kv j jv jk kj)
  have unique b x y (hx : Wld_pick_d Y R ν L b x) (hy : Wld_pick_d Y R ν L b y) : x = y := by
    obtain_dep ⟨xY,xb,i,iv,ix,im⟩ := hx
    obtain_dep ⟨yY,yb,j,jv,jy,jm⟩ := hy
    rcases oν.wellOrder.linear.compare i iv j jv with eq | ij | ji
    · exact en.2.2 i iv x (en.bound_l ix).2 y (en.bound_l jy).2 ix ((ext.eq_of_same_members i j eq).symm ▸ jy)
    · exact (jm i ij x xY ix xb).elim
    · exact (im j ji y yY jy yb).elim
  let ρ : Env M 7 := ⟨fun i => [z,a,Y,R,ν,L,ω].get i,fun _ => a⟩
  let φ : BinarySchema 8 := {
    code := closedₛ wld_step_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
      (.bound 2) (.bound 1) .newest }
  have step G n x : φ.denote (ρ.push G) n x ↔ Wld_step_d z a Y R ν L ω G n x :=
    readₛ wld_step_sat_l ext (((ρ.push G).push n).push x) ..
  have wf : Wf_rel_d ω W := by
    intro D Dω ne
    obtain_dep ⟨n,hn,min⟩ := oω.wellOrder.least D Dω ne
    refine ⟨n,hn,fun i hi edge => ?_⟩
    have h := ((ord i n).mp edge).2.2
    rcases min i hi with eq | lt
    · exact oω.wellOrder.linear.irrefl n (Dω n hn) (ext.eq_of_same_members n i eq ▸ h)
    · exact oω.wellOrder.linear.irrefl n (Dω n hn) (oω.wellOrder.linear.trans n (Dω n hn) i (Dω i hi) n (Dω n hn) lt h)
  have ht n G (nw : M.mem n ω) (_ : M.IsSetFunction I G)
      (ready : ∀ i, M.mem i ω → Rd_entry_d i n W → ∃ x, M.mem x Y ∧ Rd_entry_d i x G) :
      ∃ c, M.mem c Y ∧ φ.denote (ρ.push G) n c := by
    rcases pred n nw with rfl | ⟨i,iw,s⟩
    · exact ⟨a,aY,(step G n a).mpr (.inl ⟨rfl,rfl⟩)⟩
    · obtain_dep ⟨b,bY,ib⟩ := ready i iw ((ord i n).mpr ⟨iw,nw,s.predecessor_mem⟩)
      obtain_dep ⟨x,p⟩ := pick b bY
      exact ⟨x,p.1,(step G n x).mpr (.inr ⟨i,iw,s,b,bY,ib,p⟩)⟩
  have hu n G H c d (nw : M.mem n ω) (_ : M.IsSetFunction I G) (hf : M.IsSetFunction I H)
      (agree : ∀ i x, M.mem i ω → Rd_entry_d i n W → (Rd_entry_d i x G ↔ Rd_entry_d i x H))
      (hc : φ.denote (ρ.push G) n c) (hd : φ.denote (ρ.push H) n d) : c = d := by
    rcases (step G n c).mp hc with ⟨eq,ca⟩ | ⟨i,iw,s,x,xY,ix,p⟩ <;>
      rcases (step H n d).mp hd with ⟨eq',da⟩ | ⟨j,jw,t,y,yY,jy,q⟩
    · exact ca.trans da.symm
    · exact (oz j (eq ▸ t.predecessor_mem)).elim
    · exact (oz i (eq' ▸ s.predecessor_mem)).elim
    · have eq := Structure.SuccessorOf.predecessor_eq ext (oω.mem iw) s t
      subst j
      have xH := (agree i x iw ((ord i n).mpr ⟨iw,nw,s.predecessor_mem⟩)).mp ix
      exact unique x c d p ((hf.2 i x y xH jy).symm ▸ q)
  obtain_dep ⟨f,fn,law⟩ := wf_bounded_recursion_ops_l I ht hu ext sep union insert product pow wf
  have ff : Fn0_d ω Y f := ⟨fun p hp => by
    obtain_dep ⟨i,x,c⟩ := fn.1.1 p hp
    have h : M.PairMember I i x f := ⟨p,c,hp⟩
    exact ⟨i,fn.input_mem_of_pairMember h,x,fn.output_mem_of_pairMember h,c⟩,
    fn.2.2,fun i _ x _ y _ => fn.1.2 i x y⟩
  refine ⟨f,ff,fun i j x y s ix jy => ?_⟩
  rcases (step f j y).mp (law j y jy) with ⟨eq,_⟩ | ⟨k,kw,t,b,_,kb,p⟩
  · exact (oz i (eq ▸ s.predecessor_mem)).elim
  · have eq := Structure.SuccessorOf.predecessor_eq ext (oω.mem (ff.bound_l ix).1) s t
    subst k
    exact (fn.1.2 i b x kb ix) ▸ p.2.1

end YesMetaZFC.SetTheory
