import YesMetaZFC.Model.SetTheory.EM.Indiscernibles
import YesMetaZFC.Model.SetTheory.EM.ParameterReading
import YesMetaZFC.Model.SetTheory.EM.StandardTerm
import YesMetaZFC.Model.SetTheory.LevyReflection.Decode
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalMeasureTail

section _merged_0_StandardIndiscernibles
/-! # 实际不可分辨集的标准有限坐标真值 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

/-- 同一个内部公式码读取两条实际递增元组上的原语言真值。 -/
theorem Mc_indiscernible_d.standard_l (z : M.Models ZF)
    {ω κ c X R B u H : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (src : Smdl_d (kp_pair_l (ZF.modelsKP z)) c X R)
    (kx : M.MemberSubset κ X) (bx : M.MemberSubset B X) (ux : M.mem u X)
    (hk : M.MemberSubset H κ) (ind : Mc_indiscernible_d (kp_pair_l (ZF.modelsKP z)) ω c X B u H)
    {n m d : Nat} (φ : Formula d (n+m+1)) (closed : φ.FreeClosed)
    (a a' : Fin n → M.Domain) (b : Fin m → M.Domain)
    (ha : ∀ i, M.mem (a i) H) (ha' : ∀ i, M.mem (a' i) H) (hb : ∀ i, M.mem (b i) B)
    (inc : ∀ i j, i < j → M.mem (a i) (a j)) (inc' : ∀ i j, i < j → M.mem (a' i) (a' j)) :
    let I := kp_pair_l (ZF.modelsKP z)
    let ax i := kx _ (hk _ (ha i))
    let ax' i := kx _ (hk _ (ha' i))
    let h i := bx _ (hb i)
    Definitional.Semantics.satisfies Semantics.interpretation (pr_env_l I (R := R) src.2.1 a b u ax h ux) φ ↔
    Definitional.Semantics.satisfies Semantics.interpretation (pr_env_l I (R := R) src.2.1 a' b u ax' h ux) φ := by
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  obtain_dep ⟨a₀,l,F,r,code,read⟩ := pr_source_compile_l I z hw src φ closed bx ux
  obtain_dep ⟨N,s,hN,ss,_,si⟩ := wt_increasing_sequence_l I k hw ord a (fun i => hk _ (ha i)) inc
  obtain_dep ⟨N',t,hN',st,_,ti⟩ := wt_increasing_sequence_l I k hw ord a' (fun i => hk _ (ha' i)) inc'
  have eq := num_unique_l z.1 hN' hN
  subst N'
  obtain_dep ⟨P,hP⟩ := num_exists_l k m
  obtain_dep ⟨p,hp⟩ := wt_seq_exists_l I k b
  have tr := ind a₀ l F r N P p s t code (num_mem_l z.1 hw hN) (num_mem_l z.1 hw hP)
    (fn0_of_function_l k (hp.function_l I k hP hb))
    (fn0_of_function_l k (ss.function_l I k hN ha))
    (fn0_of_function_l k (st.function_l I k hN ha')) si ti
  exact (read a b N p s hN ss hp (fun i => kx _ (hk _ (ha i))) hb).symm.trans
    (tr.trans (read a' b N p t hN st hp (fun i => kx _ (hk _ (ha' i))) hb))

end YesMetaZFC.SetTheory.Internal
end _merged_0_StandardIndiscernibles

section _merged_1_StandardTupleTable
/-! # 标准项值的实际有限元组表 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

/-- 把一个固定源公式在真实元组图上的取值收成集合。头部参数固定，最后一槽读取候选值。 -/
theorem st_tuple_table_l (z : M.Models ZF) {c X R S Y : M.Domain}
    (src : Smem_d (kp_pair_l (ZF.modelsKP z)) c X R) (tr : M.TransitiveSet X)
    (sub : M.MemberSubset Y X) {n m : Nat} (φ : Formula 1 (n+m+1)) (cl : φ.FreeClosed)
    (p : Fin m → M.Domain) (hp : ∀ i, M.mem (p i) X) :
    let I := kp_pair_l (ZF.modelsKP z)
    ∃ V, ∀ (a : Fin n → M.Domain) s y, ∀ ha : ∀ i, M.mem (a i) X,
      Wt_seq_d I a s → M.mem s S → ∀ hy : M.mem y Y,
      (Rd_entry_d s y V ↔ Definitional.Semantics.satisfies Semantics.interpretation
        (pr_env_l I (R := R) src.1.2.1 a p y ha hp (sub y hy)) φ) := by
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  obtain_dep ⟨q,hq⟩ := wt_collect_l (fun i : Fin n => num_exists_l k i.val)
  let σ : Env M (n+m+1) := ⟨Pr_values_l q p X,fun _ => X⟩
  let B := n+m+1+2
  let x : Fin B := (Fin.last (n+m)).succ.succ
  let a₀ (i : Fin n) : Fin B := (i.castAdd m).castSucc.succ.succ
  let p₀ (i : Fin m) : Fin B := (i.natAdd n).castSucc.succ.succ
  let s₀ : Fin B := 1
  let y₀ : Fin B := 0
  let body : ∀ d, (Fin B → Term d) → (Fin n → Term d) → Formula 1 d := fun _ e w =>
    .conj (st_conj_m (fun i => rd_entry0_m (e (a₀ i)) (w i) (e s₀)))
      (.conj (st_conj_m (fun i => .mem (w i) (e x)))
        (lr_rel_m φ (e x) (Fin.lastCases (e y₀) (Fin.addCases w (fun i => e (p₀ i))))))
  let ψ : BinarySchema (n+m+1) := {
    code := closedₛ[st_bind_closed_l body (fun _ e w he hw =>
      ⟨st_conj_closed_l _ (fun i => rd_entry0_m_freeClosed _ _ _ (he (a₀ i)) (hw i) (he s₀)),
        st_conj_closed_l _ (fun i => ⟨hw i,he x⟩),
        lr_rel_closed_l φ cl _ _ (he x) (by
          intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa only [Fin.lastCases_last] using he y₀
          · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
            · simpa only [Fin.lastCases_castSucc,Fin.addCases_left] using hw j
            · simpa only [Fin.lastCases_castSucc,Fin.addCases_right] using he (p₀ j))⟩)] st_bind_m n body }
  have read (a : Fin n → M.Domain) s y (ha : ∀ i, M.mem (a i) X)
      (sa : Wt_seq_d I a s) (hy : M.mem y Y) :
      ψ.denote σ s y ↔ Definitional.Semantics.satisfies Semantics.interpretation
        (pr_env_l I (R := R) src.1.2.1 a p y ha hp (sub y hy)) φ := by
    let ρ := (σ.push s).push y
    let P (w : Fin n → M.Domain) := (∀ i, Rd_entry_d (q i) (w i) s) ∧
      ∃ hw : ∀ i, M.mem (w i) X,
        Definitional.Semantics.satisfies Semantics.interpretation
          (pr_env_l I (R := R) src.1.2.1 w p y hw hp (sub y hy)) φ
    have h := st_bind_sat_l ρ body P (by
      intro d θ e w he _
      have hq₀ i : (e (a₀ i)).eval θ = q i := (he _).trans (by
        change Pr_values_l q p X (i.castAdd m).castSucc = q i
        simp only [Pr_values_l,Fin.lastCases_castSucc,Fin.addCases_left])
      have hp₀ i : (e (p₀ i)).eval θ = p i := (he _).trans (by
        change Pr_values_l q p X (i.natAdd n).castSucc = p i
        simp only [Pr_values_l,Fin.lastCases_castSucc,Fin.addCases_right])
      have hx : (e x).eval θ = X := (he _).trans (by
        change Pr_values_l q p X (Fin.last (n+m)) = X
        exact Fin.lastCases_last)
      have hs : (e s₀).eval θ = s := he _
      have hy₀ : (e y₀).eval θ = y := he _
      let v i := (w i).eval θ
      have decode (hv : ∀ i, M.mem (v i) X) :
          Formula.satisfies θ (lr_rel_m φ (e x)
            (Fin.lastCases (e y₀) (Fin.addCases w (fun i => e (p₀ i))))) ↔
            Definitional.Semantics.satisfies Semantics.interpretation
              (pr_env_l I (R := R) src.1.2.1 v p y hv hp (sub y hy)) φ := by
        apply lr_rel_decode_l I src.1 src.2 tr φ cl _ θ _ _ hx
        intro i
        refine Fin.lastCases (by simpa only [pr_env_l,Pr_values_l,Fin.lastCases_last] using hy₀) (fun j => ?_) i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simp only [pr_env_l,Pr_values_l,Fin.lastCases_castSucc,Fin.addCases_left,v]
        · simpa only [pr_env_l,Pr_values_l,Fin.lastCases_castSucc,Fin.addCases_right] using hp₀ j
      change (_ ∧ (_ ∧ _)) ↔ P v
      simp only [st_conj_sat_l,P,v]
      have fst : (∀ i, Formula.satisfies θ (rd_entry0_m (e (a₀ i)) (w i) (e s₀))) ↔
          ∀ i, Rd_entry_d (q i) (v i) s := forall_congr' fun i => by
        rw [rd_entry0_sat_l z.1,hq₀,hs]
      have typed : (∀ i, Formula.satisfies θ (.mem (w i) (e x))) ↔ ∀ i, M.mem (v i) X :=
        forall_congr' fun i => by rw [Formula.satisfies_mem_iff,hx]
      exact and_congr fst ⟨fun ⟨hv,h⟩ => ⟨typed.mp hv,(decode (typed.mp hv)).mp h⟩,
        fun ⟨hv,h⟩ => ⟨typed.mpr hv,(decode hv).mpr h⟩⟩)
    simp only [schema_read, ψ]
    refine h.trans ⟨?_,?_⟩
    · rintro ⟨w,hw,wx,v⟩
      have eq : w = a := funext fun i => by
        obtain_dep ⟨j,hj,e⟩ := (sa.entries (q i) (w i)).mp (hw i)
        have ij : j = i := Fin.ext (num_injective_l k hj (hq i))
        exact ij ▸ e.symm
      subst w
      exact v
    · intro v
      exact ⟨a,fun i => (sa.entries _ _).mpr ⟨i,hq i,rfl⟩,ha,v⟩
  obtain_dep ⟨D,prod⟩ := ZF.exists_cartesianProduct z I S Y
  obtain_dep ⟨V,sep⟩ := ZF.separation_exists_d z (UnarySchema.relationMember kpair_convention_l ψ) σ D
  refine ⟨V,fun a s y ha sa hs hy => ⟨?_,?_⟩⟩
  · rintro ⟨d,code,hd⟩
    obtain_dep ⟨s',y',code',h⟩ := (Formula.satisfies_relationMember_iff I ψ σ d).mp ((sep d).mp hd).2
    obtain ⟨rfl,rfl⟩ := I.injective code' code
    exact (read a _ _ ha sa hy).mp h
  · intro v
    obtain_dep ⟨d,code⟩ := I.total s y
    exact ⟨d,code,(sep d).mpr ⟨(prod d).mpr ⟨s,hs,y,hy,code⟩,
      (Formula.satisfies_relationMember_iff I ψ σ d).mpr ⟨s,y,code,(read a s y ha sa hy).mpr v⟩⟩⟩

end YesMetaZFC.SetTheory.Internal
end _merged_1_StandardTupleTable

section _merged_2_TailRegression
/-! # 正规测度给项的实际回归取值 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

theorem em_tail_exists_l {H : M.Domain}
    (ord : ∀ x, M.mem x H → M.IsOrdinal x)
    (next : ∀ x, M.mem x H → ∃ y, M.mem y H ∧ M.mem x y)
    (n : Nat) {x : M.Domain} (hx : M.mem x H) :
    ∃ a : Fin (n+1) → M.Domain, a 0 = x ∧ (∀ i, M.mem (a i) H) ∧
      ∀ i j, i < j → M.mem (a i) (a j) := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => x,rfl,fun _ => hx,fun i j hij => (by omega : False).elim⟩
  | succ n ih =>
    obtain_dep ⟨y,hy,xy⟩ := next x hx
    obtain_dep ⟨a,ay,ha,inc⟩ := ih hy
    refine ⟨Fin.cases x a,rfl,Fin.cases hx ha,?_⟩
    intro i j
    refine Fin.cases (fun j => ?_) (fun i j => ?_) i j
    · refine Fin.cases (fun h => (Nat.not_lt_zero _ h).elim) (fun j _ => ?_) j
      change M.mem x (a j)
      by_cases eq : j = 0
      · simpa only [eq,ay] using xy
      · have h : (0 : Fin (n+1)) < j := Nat.pos_of_ne_zero (fun e => eq (Fin.ext e))
        exact (ord (a j) (ha j)).transitive (a 0) (inc 0 j h) x (ay.symm ▸ xy)
    · refine Fin.cases (fun h => (Nat.not_lt_zero _ h).elim) (fun j h => ?_) j
      exact inc i j (Nat.lt_of_succ_lt_succ h)

/-- 两段相隔的尾列在同一个源公式下确实取同值。正规性用在由实际元组表
    构造的最小回归函数上。 -/
theorem st_separated_values_l (z : M.Models ZF) {ω κ U H c X R : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (src : Smem_d (kp_pair_l (ZF.modelsKP z)) c X R)
    (tr : M.TransitiveSet X) (sub : M.MemberSubset κ X)
    (hU : FilterZF.Maximal_d (ℳ := M) κ U) (nc : Ed_nonprincipal_d U)
    (cp : Ed_complete_d κ κ U) (nm : Nm_normal_d κ U) (hH : M.mem H U)
    {n m : Nat} (φ : Formula 1 (n+1+m+1)) (cl : φ.FreeClosed)
    (p : Fin m → M.Domain) (hp : ∀ i, M.mem (p i) X)
    (ready : ∀ (a : Fin (n+1) → M.Domain) (ha : ∀ i, M.mem (a i) H),
      (∀ i j, i < j → M.mem (a i) (a j)) → ∃ y, ∃ hy : M.mem y (a 0),
        Definitional.Semantics.satisfies Semantics.interpretation
          (pr_env_l (kp_pair_l (ZF.modelsKP z)) (R := R) src.1.2.1 a p y
            (fun i => sub _ (hU.1.1 H hH _ (ha i))) hp
            (tr (a 0) (sub _ (hU.1.1 H hH _ (ha 0))) y hy)) φ) :
    ∃ (a b : Fin (n+1) → M.Domain) (y : M.Domain),
      ∃ ha : ∀ i, M.mem (a i) H, ∃ hb : ∀ i, M.mem (b i) H, ∃ hy : M.mem y κ,
      (∀ i j, i < j → M.mem (a i) (a j)) ∧ (∀ i j, i < j → M.mem (b i) (b j)) ∧
      (∀ i j, M.mem (a i) (b j)) ∧
      Definitional.Semantics.satisfies Semantics.interpretation
        (pr_env_l (kp_pair_l (ZF.modelsKP z)) (R := R) src.1.2.1 a p y
          (fun i => sub _ (hU.1.1 H hH _ (ha i))) hp (sub y hy)) φ ∧
      Definitional.Semantics.satisfies Semantics.interpretation
        (pr_env_l (kp_pair_l (ZF.modelsKP z)) (R := R) src.1.2.1 b p y
          (fun i => sub _ (hU.1.1 H hH _ (hb i))) hp (sub y hy)) φ := by
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  have HK := hU.1.1 H hH
  obtain_dep ⟨N,hN⟩ := num_exists_l k (n+1)
  obtain_dep ⟨o,ho⟩ := num_exists_l k 0
  obtain_dep ⟨F,func⟩ := ZF.exists_functionSpace z I N H
  let σ : Env M 1 := ⟨fun _ => N,fun _ => N⟩
  let ψ : UnarySchema 1 := { code := closedₛ Formula.isIncreasingOrdinalSequence kpair_convention_l .newest (.bound 1) }
  obtain_dep ⟨S,sep⟩ := ZF.separation_exists_d z ψ σ F
  have typed s : M.mem s S ↔ M.IsSetFunctionFromTo I s N H ∧ M.IsIncreasingOrdinalSequence I s N :=
    (sep s).trans (and_congr (func s) (readₛ Formula.satisfies_isIncreasingOrdinalSequence_iff I z.1 ..))
  obtain_dep ⟨V,table⟩ := st_tuple_table_l z (S := S) src tr sub φ cl p hp
  have total x (hx : M.mem x H) : ∃ s y, M.mem s S ∧ Rd_entry_d o x s ∧ Rd_entry_d s y V ∧ M.mem y x := by
    obtain_dep ⟨a,ax,ha,inc⟩ := em_tail_exists_l (fun j hj => ord.mem (HK j hj))
      (fun j hj => nm_large_unbounded_l z ord hU nc cp hH j (HK j hj)) n hx
    obtain_dep ⟨N',s,hN',sa,_,si⟩ := wt_increasing_sequence_l I k hw ord a (fun i => HK _ (ha i)) inc
    have eq := num_unique_l z.1 hN' hN
    subst N'
    have hS := (typed s).mpr ⟨sa.function_l I k hN ha,si⟩
    obtain_dep ⟨y,yx,hy⟩ := ready a ha inc
    have yκ := ord.transitive x (HK x hx) y (ax ▸ yx)
    exact_pack ⟨s,y,hS,(sa.entries o x).mpr ⟨0,ho,ax⟩,
      (table a s y (fun i => sub _ (HK _ (ha i))) sa hS yκ).mpr hy,ax ▸ yx⟩
  obtain_dep ⟨x,x',s,t,y,hx,_,hs,ht,_,ot,sy,ty,yx,before⟩ :=
    nm_equal_separated_l z hw ord hU nc cp nm hH
      (fun s hs => ⟨N,num_mem_l z.1 hw hN,((typed s).mp hs).1.mono_target_l I HK⟩) total
  have vector s (hs : M.mem s S) : ∃ a : Fin (n+1) → M.Domain, Wt_seq_d I a s ∧
      (∀ i, M.mem (a i) H) ∧ ∀ i j, i < j → M.mem (a i) (a j) := by
    obtain_dep ⟨a,sa,ha⟩ := wt_seq_decode_l I k hN ((typed s).mp hs).1
    refine ⟨a,sa,ha,?_⟩
    intro i j ij
    obtain_dep ⟨p,hp⟩ := num_exists_l k i.val
    obtain_dep ⟨q,hq⟩ := num_exists_l k j.val
    exact ((typed s).mp hs).2.2 p (num_lt_l z.1 hp hN i.isLt) q (num_lt_l z.1 hq hN j.isLt)
      (num_lt_l z.1 hp hq ij) (a i) (a j)
      ((sa.entries p (a i)).mpr ⟨i,hp,rfl⟩) ((sa.entries q (a j)).mpr ⟨j,hq,rfl⟩)
  obtain_dep ⟨a,sa,ha,ia⟩ := vector s hs
  obtain_dep ⟨b,tb,hb,ib⟩ := vector t ht
  have first : b 0 = x' := ((typed t).mp ht).1.1.2 o (b 0) x'
    ((tb.entries o (b 0)).mpr ⟨0,ho,rfl⟩) ot
  have hy := ord.transitive x (HK x hx) y yx
  refine_pack ⟨a,b,y,ha,hb,hy,ia,ib,?_,(table a s y _ sa hs hy).mp sy,(table b t y _ tb ht hy).mp ty⟩
  intro i j
  obtain_dep ⟨q,hq⟩ := num_exists_l k i.val
  have le := before q (a i) ((sa.entries q (a i)).mpr ⟨i,hq,rfl⟩)
  refine Fin.cases (first.symm ▸ le) (fun j => ?_) j
  exact (ord.mem (HK _ (hb j.succ))).transitive (b 0) (ib 0 j.succ (by simp)) (a i) (first.symm ▸ le)

end YesMetaZFC.SetTheory.Internal
end _merged_2_TailRegression
