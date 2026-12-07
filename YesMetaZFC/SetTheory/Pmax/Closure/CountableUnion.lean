import YesMetaZFC.SetTheory.Pmax.Closure.WeakClub
import YesMetaZFC.SetTheory.Pmax.Condition.OrderCountable

/-! # 工作模型中一族可数集的统一枚举 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

private set_predicate Cl_row_count_d / cl_row_count_m (U F ω i e) in M using (Extensional M) :=
  ⟪∃ A ∈ U, rd_entry0_sat_l(i,A,F) ∧ Co_inj0_d(A,ω,e)⟫

private theorem cl_row_count_delta_l {n} (U F ω i e : Term n) :
    (cl_row_count_m U F ω i e).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (co_inj0_delta_l ..))

private set_predicate Cl_count_pick_d / cl_count_pick_m (B e U F ω i s) in M using (Extensional M) :=
  ⟪∃ f ∈ B, rd_entry0_sat_l(s,f,e) ∧ Cl_row_count_d(U,F,ω,i,f)⟫

private theorem cl_count_pick_delta_l {n} (B e U F ω i s : Term n) :
    (cl_count_pick_m B e U F ω i s).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (cl_row_count_delta_l ..))

private set_predicate Cl_union_value_d / cl_union_value_m (P X ω U F ν J e d D t y) in M :=
  ⟪∃ p ∈ P, ∃ i ∈ X, ∃ n ∈ ω, ∃ A ∈ U, ∃ s ∈ ν, ∃ f ∈ D,
    kpair0_sat_l(p,i,n) ∧ rd_entry0_sat_l(p,t,J) ∧ rd_entry0_sat_l(i,A,F) ∧
    rd_entry0_sat_l(i,s,e) ∧ rd_entry0_sat_l(s,f,d) ∧ y ∈ A ∧ rd_entry0_sat_l(y,n,f)⟫

private theorem cl_union_value_delta_l {n} (P X ω U F ν J e d D t y : Term n) :
    (cl_union_value_m P X ω U F ν J e d D t y).IsDelta0 := by
  iterate 6 apply Formula.IsDelta0.existsMem
  exact .conj (kpair0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <|
    .conj (rd_entry0_delta_l ..) <| .conj (rd_entry0_delta_l ..) <| .conj (.mem ..) (rd_entry0_delta_l ..)

/-- 对计数图作一次有界收集，从候选图的序数枚举中逐行选取。
    把配对指标嵌进给定目标索引集，空位用同一个原元素补齐。 -/
theorem cl_countable_family_surjection_l (K : M.Models KP)
    (choice : ∀ A, ∃ ν e, M.IsOrdinal ν ∧ M.IsSetBijectionFromTo (kp_pair_l K) e ν A)
    {ω X κ θ U F P J b : M.Domain} (fn : Fn0_d X U F)
    (count : ∀ i A, Rd_entry_d i A F → M.CardinalLessOrEqual (kp_pair_l K) A ω)
    (cover : ∀ y, M.mem y θ ↔ ∃ i A, Rd_entry_d i A F ∧ M.mem y A)
    (prod : M.IsCartesianProduct (kp_pair_l K) P X ω)
    (pack : M.IsSetInjectionFromTo (kp_pair_l K) J P κ) (bθ : M.mem b θ) :
    ∃ p, Fn0_d κ θ p ∧ M.IsSetSurjectiveOnto (kp_pair_l K) p κ θ := by
  classical
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ cl_row_count_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
    delta0 := deltaₛ cl_row_count_delta_l .. }
  let ρ : Env M 3 := ⟨fun i => [U,F,ω].get i,fun _ => ω⟩
  have sat i f : φ.toBinarySchema.denote ρ i f ↔ Cl_row_count_d U F ω i f := readₛ cl_row_count_sat_l K.1 ..
  obtain ⟨D,hD⟩ := KP.collection_exists_d K φ ρ X (fun i hi => by
    obtain_dep ⟨A,aU,iA⟩ := fn.2.1 i hi
    obtain_dep ⟨f,hf⟩ := count i A iA
    exact ⟨f,(sat i f).mpr ⟨A,aU,iA,(co_inj0_iff_l K).mpr hf⟩⟩)
  obtain_dep ⟨ν,d,oν,enum⟩ := choice D
  let ψ : Delta0BinarySchema 5 := {
    code := closedₛ cl_count_pick_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest
    delta0 := deltaₛ cl_count_pick_delta_l .. }
  let η : Env M 5 := ⟨fun i => [D,d,U,F,ω].get i,fun _ => ω⟩
  have pick i s : ψ.toBinarySchema.denote η i s ↔ Cl_count_pick_d D d U F ω i s := readₛ cl_count_pick_sat_l K.1 ..
  obtain_dep ⟨e,ef,hpick⟩ := cl_least_ordinal_l K ψ η oν (X := X) (fun i hi => by
    obtain_dep ⟨f,fD,hf⟩ := hD i hi
    obtain_dep ⟨s,sν,sf⟩ := enum.2 f fD
    exact ⟨s,sν,(pick i s).mpr ⟨f,fD,sf,(sat i f).mp hf⟩⟩)
  have valid {i s f A} (is : Rd_entry_d i s e) (sf : Rd_entry_d s f d) (ia : Rd_entry_d i A F) :
      M.IsSetInjectionFromTo (kp_pair_l K) f A ω := by
    obtain_dep ⟨h,_,sh,B,_,ib,inj⟩ := (pick i s).mp (hpick i s is)
    have eq := enum.1.1.1.2 s h f sh sf
    have ab := (fn0_function_l K fn).1.2 i B A ib ia
    exact (co_inj0_iff_l K).mp (eq ▸ ab ▸ inj)
  -- 元素只由配对指标、阶段载体及已选择的计数图读取。
  let T : Delta0BinarySchema 12 := {
    code := closedₛ .disj
      (cl_union_value_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
        (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 1) .newest)
      (.conj (Formula.extensionalEq .newest (.bound 13))
        (Formula.forallMem (.bound 12) (.neg
          (cl_union_value_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
            (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 2) .newest))))
    delta0 := deltaₛ .disj (cl_union_value_delta_l ..)
      (.conj (.atom ..) (.forallMem _ (.neg (cl_union_value_delta_l ..)))) }
  let ξ : Env M 12 := ⟨fun i => [P,X,ω,U,F,ν,J,e,d,D,θ,b].get i,fun _ => b⟩
  have read t y : T.toBinarySchema.denote ξ t y ↔ Cl_union_value_d P X ω U F ν J e d D t y ∨
      y = b ∧ ∀ x, M.mem x θ → ¬ Cl_union_value_d P X ω U F ν J e d D t x := by
    simp only [T,schema_eval,Formula.satisfies_disj_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_extensionalEq_iff_eq K.1,Formula.satisfies_forallMem_iff,
      Formula.satisfies_neg_iff,cl_union_value_sat_l (hE := K.1)]
    rfl
  have bound {t y} (r : Cl_union_value_d P X ω U F ν J e d D t y) : M.mem y θ := by
    obtain_dep ⟨p,_,i,_,n,_,A,_,s,_,f,_,tag,pt,iA,is,sf,yA,yn⟩ := r
    exact (cover y).mpr ⟨i,A,iA,yA⟩
  have single {t y x} (r : Cl_union_value_d P X ω U F ν J e d D t y)
      (v : Cl_union_value_d P X ω U F ν J e d D t x) : y = x := by
    obtain_dep ⟨p,_,i,_,n,_,A,_,s,_,f,_,tag,pt,iA,is,sf,_,yn⟩ := r
    obtain_dep ⟨q,_,j,_,m,_,C,_,u,_,h,_,tag',qt,jC,ju,uh,_,xm⟩ := v
    obtain rfl := pack.2 p q t pt qt
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    obtain rfl := (fn0_function_l K ef).1.2 i s u is ju
    obtain rfl := enum.1.1.1.2 s f h sf uh
    exact (valid is sf iA).2 y x n yn xm
  obtain_dep ⟨p,pf,values⟩ := co_bounded_graph_l K T ξ (A := κ) (B := θ) (fun t _ => by
    by_cases h : ∃ y, M.mem y θ ∧ Cl_union_value_d P X ω U F ν J e d D t y
    · obtain_dep ⟨y,yθ,r⟩ := h
      exact ⟨y,yθ,(read t y).mpr (.inl r)⟩
    · exact ⟨b,bθ,(read t b).mpr (.inr ⟨rfl,fun x hx r => h ⟨x,hx,r⟩⟩)⟩)
    (fun t _ y x hy hx => by
      rcases (read t y).mp hy with q | ⟨yb,no⟩ <;> rcases (read t x).mp hx with r | ⟨xb,none⟩
      · exact single q r
      · exact (none y (bound q) q).elim
      · exact (no x (bound r) r).elim
      · exact yb.trans xb.symm)
  refine ⟨p,pf,fun y yθ => ?_⟩
  obtain_dep ⟨i,A,iA,ya⟩ := (cover y).mp yθ
  have ⟨iX,aU⟩ := fn.bound_l iA
  obtain_dep ⟨s,sν,is⟩ := ef.2.1 i iX
  obtain_dep ⟨f,fd,sf⟩ := enum.1.1.2.2 s sν
  obtain_dep ⟨n,nw,yn⟩ := (valid is sf iA).1.2.2 y ya
  obtain_dep ⟨q,tag⟩ := (kp_pair_l K).total i n
  have qP := (prod q).mpr ⟨i,iX,n,nw,tag⟩
  obtain_dep ⟨t,tκ,qt⟩ := pack.1.2.2 q qP
  exact ⟨t,tκ,(values t y).mpr ⟨tκ,(read t y).mpr (.inl ⟨q,qP,i,iX,n,nw,A,aU,s,sν,f,fd,
    tag,qt,iA,is,sf,ya,yn⟩)⟩⟩

end YesMetaZFC.SetTheory.Pmax
