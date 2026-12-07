import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredBranch

/-! # 固定高层目标中的返回像递推 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 在固定高层目标里从旧返回像取函数，在低层返回图给出的种子上取值。 -/
set_predicate Nm_target_value_d / nm_target_value_m (ω κ L U H η y) in M :=
  ⟪∃ a a' n D f, n ∈ ω ∧ esp_fn(n,L,a) ∧
    (∀ i j x, esp_entry(i,x,a) → esp_entry(j,x,a) → esp_eq(i,j)) ∧ Ep_space_d(κ,n,D) ∧
    f ∈ H ∧ esp_fn(D,U,f) ∧ esp_entry(a,a',η) ∧ esp_entry(a',y,f)⟫

/-- 内部函数性可沿同一初等图反向读取，值域界由源模型自己见证。 -/
private theorem nm_fun_pull_l {ω c d X R Y S σ D D' f f' : M.Domain}
    (hw : M.IsOmega ω) (mx : Smem_d I c X R) (my : Smem_d I d Y S)
    (xt : M.TransitiveSet X) (yt : M.TransitiveSet Y) (map : Smap_d I ω c d X Y σ)
    (dd : Rd_entry_d D D' σ) (ff : Rd_entry_d f f' σ) :
    Rf_fun_d I Y S D' f' → Rf_fun_d I X R D f := by
  let d₀ : (smdl_structure_l I (R := R) mx.1.2.1).Domain := ⟨D,map.1.1.input_mem_of_pairMember dd⟩
  let f₀ : (smdl_structure_l I (R := R) mx.1.2.1).Domain := ⟨f,map.1.1.input_mem_of_pairMember ff⟩
  let d₁ : (smdl_structure_l I (R := S) my.1.2.1).Domain := ⟨D',map.1.1.output_mem_of_pairMember dd⟩
  let f₁ : (smdl_structure_l I (R := S) my.1.2.1).Domain := ⟨f',map.1.1.output_mem_of_pairMember ff⟩
  let ρ : Env (smdl_structure_l I (R := R) mx.1.2.1) 2 := ⟨Fin.cases d₀ (fun _ => f₀),fun _ => d₀⟩
  let η : Env (smdl_structure_l I (R := S) my.1.2.1) 2 := ⟨Fin.cases d₁ (fun _ => f₁),fun _ => d₁⟩
  have ex := (rf_ext_mem_l I Z.1 xt mx).native_l I mx.1.2.1
  have ey := (rf_ext_mem_l I Z.1 yt my).native_l I my.1.2.1
  let φ : Formula 1 2 := .existsE (fn0_m (.bound 1) .newest (.bound 2))
  have tr := smap_source_l I Z hw mx.1 my.1 map φ (by exact fn0_m_freeClosed _ _ _ rfl rfl rfl)
    ρ η (Fin.cases dd (fun _ => ff))
  simp only [φ,Formula.satisfies_exists_iff,fn0_sat_l ex,fn0_sat_l ey] at tr
  exact fun h => (rf_fun_native_l I mx.1.2.1 ex d₀ f₀).mpr
    (tr.mpr ((rf_fun_native_l I my.1.2.1 ey d₁ f₁).mp h))

/-- 旧高层返回像已知后，下一像的运算完全在固定目标里进行。
临界点的目标值和种子图来自低层，源高层图只用于证明两种取值相同。 -/
theorem nm_seed_image_target_l {ω κ κ' μ L K K' P U c d R S σ η H : M.Domain}
    (source : Ep_source_d I ω κ K P R) (target : Ep_source_d I ω μ K' U S)
    (mx : Smem_d I c P R) (my : Smem_d I d U S) (map : Smap_d I ω c d P U σ)
    (kk : Rd_entry_d κ κ' σ) (range : M.IsRangeOf I H σ) :
    ∀ y, Nm_seed_image_d ω κ L P σ η y ↔ Nm_target_value_d ω κ' L U H η y := by
  have hw := source.omega
  have xt := source.transitive
  have yt := target.transitive
  have space n D (hn : M.mem n ω) (ds : Ep_space_d κ n D) :
      ∃ D', Rd_entry_d D D' σ ∧ Ep_space_d κ' n D' := by
    obtain_dep ⟨D',_,dd⟩ := map.1.1.2.2 D (source.space_mem_l Z hn ds)
    exact ⟨D',dd,ep_space_map_l Z source target mx my map kk hn ds dd⟩
  intro y
  constructor
  · rintro ⟨a,a',n,D,f,hn,fa,inj,ds,hf,fn,aa,f',ff,ay⟩
    obtain_dep ⟨D',dd,ds'⟩ := space n D hn ds
    have rf := (rf_fun_mem_l I Z.1 xt mx (map.1.1.input_mem_of_pairMember dd)).mpr (source.function_l Z hf fn)
    have moved := rf.map_l I Z hw mx.1 my.1 map dd ff
    have actual := (rf_fun_mem_l I Z.1 yt my (map.1.1.output_mem_of_pairMember dd)).mp moved
    exact_pack ⟨a,a',n,D',f',hn,fa,inj,ds',(range f').mpr ⟨f,ff⟩,actual.function_l yt,aa,ay⟩
  · rintro ⟨a,a',n,D',f',hn,fa,inj,ds',hf',fn',aa,ay⟩
    obtain_dep ⟨D,_,ds⟩ := source.space_l Z hn
    obtain_dep ⟨D₀,dd,ds₀⟩ := space n D hn ds
    have eq := Z.1.eq_of_same_members D₀ D' (fun x => (ds₀ x).trans (ds' x).symm)
    subst D₀
    obtain_dep ⟨f,ff⟩ := (range f').mp hf'
    have fU := map.1.1.output_mem_of_pairMember ff
    have rf := (rf_fun_mem_l I Z.1 yt my (map.1.1.output_mem_of_pairMember dd)).mpr (target.function_l Z fU fn')
    have pulled := nm_fun_pull_l Z hw mx my xt yt map dd ff rf
    have actual := (rf_fun_mem_l I Z.1 xt mx (map.1.1.input_mem_of_pairMember dd)).mp pulled
    exact_pack ⟨a,a',n,D,f,hn,fa,inj,ds,actual.1,actual.function_l xt,aa,f',ff,ay⟩

set_predicate Nm_active_value_d / nm_active_value_m (ω C F U ξ k i p A y) in M :=
  ⟪∃ κ ℓ f σ κ₁ L r K η, It_payload_d(p,κ,ℓ,f) ∧ esp_entry(ξ,σ,C) ∧
    esp_entry(κ,κ₁,σ) ∧ esp_entry(ℓ,L,σ) ∧ esp_entry(k,r,F) ∧
    esp_entry(κ₁,K,r) ∧ esp_entry(i,η,F) ∧ Nm_target_value_d(ω,K,L,U,A,η,y)⟫

/-- 活动步读原操作和坍塌参数，填充步沿树前驱保留其返回像。 -/
set_predicate Nm_branch_value_d / nm_branch_value_m (ω B T E C F U H₀ i P y) in M :=
  ⟪(i ∈ B ∧ (∃ ξ k p A, KP.succ0_sat_l(i,ξ) ∧ it_pred_sat_l(T,k,i) ∧
    esp_entry(ξ,p,E) ∧ esp_entry(k,A,P) ∧
    ((Formula.satisfies_isEmpty_iff(p) ∧ y ∈ A) ∨ Nm_active_value_d(ω,C,F,U,ξ,k,i,p,A,y)))) ∨
    (¬ i ∈ B ∨ (Formula.satisfies_isEmpty_iff(i) ∧ y ∈ H₀))⟫

set_predicate Nm_range_op_d / nm_range_op_m (ω B T E C F U H₀ P A) in M using I :=
  ⟪∃ i, esp_domain(i,P) ∧ (∀ y, y ∈ A ↔ y ∈ U ∧ Nm_branch_value_d(ω,B,T,E,C,F,U,H₀,i,P,y))⟫

/-- 在原指标序数上递归形成一张内部的返回像表。每一行读取同一原树、
坍塌表及返回腿，而历史中只保存固定目标的子集。 -/
theorem nm_range_table_l {ω B T E C F U H₀ : M.Domain} (hw : M.IsOmega ω) :
    ∃ H, M.IsSequenceOfLength I H ω ∧
      ∀ i A, Rd_entry_d i A H → ∃ P, M.IsRestrictionOf I P H i ∧
        ∀ y, M.mem y A ↔ M.mem y U ∧ Nm_branch_value_d ω B T E C F U H₀ i P y := by
  let ρ : Env M 8 := ⟨fun i => [ω,B,T,E,C,F,U,H₀].get i,fun _ => ω⟩
  let φ : BinarySchema 8 := {
    code := closedₛ nm_range_op_m (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 1) .newest }
  have sat P A : φ.denote ρ P A ↔ Nm_range_op_d Z ω B T E C F U H₀ P A :=
    readₛ nm_range_op_sat_l Z Z.1 ..
  let ψ : UnarySchema 10 := {
    code := closedₛ nm_branch_value_m (.bound 1) (.bound 2) (.bound 3)
      (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) .newest }
  have op : M.IsClassFunctionOnTransfiniteSequences I (φ.denote ρ) := by
    intro P hP
    obtain_dep ⟨i,_,_,dom⟩ := hP
    let η : Env M 10 := ⟨fun j => [ω,B,T,E,C,F,U,H₀,i,P].get j,fun _ => ω⟩
    have read y : ψ.denote η y ↔ Nm_branch_value_d ω B T E C F U H₀ i P y :=
      readₛ nm_branch_value_sat_l Z.1 ..
    obtain_dep ⟨A,sep⟩ := ZF.separation_exists_d Z ψ η U
    have chart y := (sep y).trans (and_congr_right fun _ => read y)
    refine ⟨A,(sat P A).mpr ⟨i,dom,chart⟩,?_⟩
    intro D hd
    obtain_dep ⟨j,dj,ds⟩ := (sat P D).mp hd
    have eq := dj.eq Z.1 dom
    subst j
    exact Z.1.eq_of_same_members D A (fun y => (ds y).trans (chart y).symm)
  obtain_dep ⟨H,seq,steps⟩ := ZF.recursiveSequence_exists Z I ρ φ op (hw.isOrdinal kp)
  refine ⟨H,seq,fun i A ia => ?_⟩
  obtain_dep ⟨P,rest,step⟩ := steps i ((seq.2.2 i).mpr ⟨A,ia⟩) A ia
  have dom : M.IsDomainOf I i P := by
    intro x
    exact ⟨fun hx => (seq.2.2 x).mp ((hw.isOrdinal kp).transitive i
        ((seq.2.2 i).mpr ⟨A,ia⟩) x hx) |>.imp fun y xy => (rest.2 x y).mpr ⟨hx,xy⟩,
      fun ⟨y,xy⟩ => ((rest.2 x y).mp xy).1⟩
  obtain_dep ⟨j,dj,read⟩ := (sat P A).mp step
  exact ⟨P,rest,(dj.eq Z.1 dom) ▸ read⟩

/-- 回到指定树前驱，排除同一条活动边在递推式中的重复表示。 -/
theorem nm_branch_value_step_l {ω B T E C F U H₀ i ξ k p A P y : M.Domain}
    (order : It_order_d ω T) (hi : M.mem i ω) (bi : M.mem i B)
    (succ : M.SuccessorOf i ξ) (pred : It_pred_d T k i)
    (ef : M.IsSetFunction I E) (pf : M.IsSetFunction I P)
    (ep : Rd_entry_d ξ p E) (pa : Rd_entry_d k A P) :
    Nm_branch_value_d ω B T E C F U H₀ i P y ↔
      ((∀ x, ¬ M.mem x p) ∧ M.mem y A) ∨ Nm_active_value_d ω C F U ξ k i p A y := by
  have ord := order.ordinal.mem hi
  have before (x : M.Domain) (hx : M.mem x i) := order.ordinal.transitive i hi x hx
  constructor
  · rintro (⟨_,ξ',k',p',A',s,t,m,a,step⟩ | (no | ⟨empty,_⟩))
    · have eξ : ξ' = ξ := by
        rcases (succ ξ').mp s.predecessor_mem with lt | eq
        · rcases (s ξ).mp succ.predecessor_mem with gt | eq
          · exact (KP.mem_irrefl_d kp ξ ((ord.mem succ.predecessor_mem).transitive ξ' lt ξ gt)).elim
          · exact (Z.1.eq_of_same_members ξ ξ' eq).symm
        · exact Z.1.eq_of_same_members ξ' ξ eq
      have ek : k' = k := by
        have k'i := (t.2 k').mpr (Or.inr (order.refl k' (before k' t.1)))
        have ki := (pred.2 k).mpr (Or.inr (order.refl k (before k pred.1)))
        rcases (pred.2 k').mp k'i with eq | edge
        · exact (KP.mem_irrefl_d kp i (eq ▸ t.1)).elim
        · rcases order.forward k' k edge with eq | lt
          · exact eq
          · rcases (t.2 k).mp ki with eq | edge'
            · exact (KP.mem_irrefl_d kp i (eq ▸ pred.1)).elim
            · rcases order.forward k k' edge' with eq | gt
              · exact eq.symm
              · exact (KP.mem_irrefl_d kp k (ord.transitive k' t.1 k gt |> fun hk =>
                  (ord.mem hk).transitive k' lt k gt)).elim
      subst ξ' k'
      have pp := ef.2 ξ p' p m ep
      have aa := pf.2 k A' A a pa
      subst p' A'
      exact step
    · exact (no bi).elim
    · exact (empty k pred.1).elim
  · intro step
    exact Or.inl ⟨bi,ξ,k,p,A,succ,pred,ep,pa,step⟩

/-- 活动步中的扩展器载荷、所属坍塌与两个返回腿均由它们原来的列确定。 -/
theorem nm_active_value_read_l {ω C F U ξ k i p A y κ ℓ f σ κ₁ L r K η : M.Domain}
    (cf : M.IsSetFunction I C) (sf : M.IsSetFunction I σ) (ff : M.IsSetFunction I F)
    (rf : M.IsSetFunction I r) (payload : It_payload_d p κ ℓ f)
    (cs : Rd_entry_d ξ σ C) (kk : Rd_entry_d κ κ₁ σ) (ll : Rd_entry_d ℓ L σ)
    (kr : Rd_entry_d k r F) (kK : Rd_entry_d κ₁ K r) (iη : Rd_entry_d i η F) :
    Nm_active_value_d ω C F U ξ k i p A y ↔ Nm_target_value_d ω K L U A η y := by
  constructor
  · rintro ⟨κ',ℓ',f',σ',κ₁',L',r',K',η',pay,cs',kk',ll',kr',kK',iη',val⟩
    obtain_dep ⟨a,b,c⟩ := pay.unique_l payload
    subst κ' ℓ' f'
    have es := cf.2 ξ σ' σ cs' cs
    have er := ff.2 k r' r kr' kr
    have eh := ff.2 i η' η iη' iη
    subst σ' r' η'
    have ek := sf.2 κ κ₁' κ₁ kk' kk
    have el := sf.2 ℓ L' L ll' ll
    subst κ₁' L'
    exact rf.2 κ₁ K' K kK' kK ▸ val
  · intro val
    exact_pack ⟨κ,ℓ,f,σ,κ₁,L,r,K,η,payload,cs,kk,ll,kr,kK,iη,val⟩

end YesMetaZFC.SetTheory.LargeCardinal
