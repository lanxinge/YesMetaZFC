import YesMetaZFC.SetTheory.Pmax.Condition.ConditionTheory
import YesMetaZFC.SetTheory.Pmax.Hull.BranchRecursion
import YesMetaZFC.SetTheory.KP.Ordinal
import YesMetaZFC.SetTheory.KP.Sigma1Graph

/-! # 由部分选择函数树得到条件内部的统一选择 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

theorem co_bounded_graph_l (K : M.Models KP) {n} (φ : Delta0BinarySchema n) (ρ : Env M n) {A B : M.Domain}
    (total : ∀ x, M.mem x A → ∃ y, M.mem y B ∧ φ.toBinarySchema.denote ρ x y)
    (unique : ∀ x, M.mem x A → ∀ y z, φ.toBinarySchema.denote ρ x y → φ.toBinarySchema.denote ρ x z → y = z) :
    ∃ F, Fn0_d A B F ∧ ∀ x y, Rd_entry_d x y F ↔ M.mem x A ∧ φ.toBinarySchema.denote ρ x y := by
  let ψ := S1_binary.of_delta0 φ
  have sat x y := S1_binary.of_delta0_sat_l φ ρ x y
  obtain_dep ⟨F,spec⟩ := KP.s1_graph_l K ψ ρ A
    (fun x hx => (total x hx).imp fun y h => (sat x y).mpr h.2)
    (fun x hx y z hy hz => unique x hx y z ((sat x y).mp hy) ((sat x z).mp hz))
  have read x y : Rd_entry_d x y F ↔ M.mem x A ∧ φ.toBinarySchema.denote ρ x y := by
    refine ⟨fun ⟨p,tag,pF⟩ => ?_,fun ⟨xA,h⟩ => ?_⟩
    · obtain_dep ⟨a,aA,b,h,tag'⟩ := (spec p).mp pF
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
      exact ⟨aA,(sat x y).mp h⟩
    · obtain_dep ⟨p,tag⟩ := (kp_pair_l K).total x y
      exact ⟨p,tag,(spec p).mpr ⟨x,xA,y,(sat x y).mpr h,tag⟩⟩
  refine ⟨F,⟨?_,fun x hx => (total x hx).imp fun y h => ⟨h.1,(read x y).mpr ⟨hx,h.2⟩⟩,
    fun x hx y _ z _ xy xz => unique x hx y z ((read x y).mp xy).2 ((read x z).mp xz).2⟩,read⟩
  intro p pF
  obtain_dep ⟨x,hx,y,hy,tag⟩ := (spec p).mp pF
  obtain_dep ⟨z,zB,hz⟩ := total x hx
  exact ⟨x,hx,y,(unique x hx z y hz ((sat x y).mp hy)) ▸ zB,tag⟩

/-- 在给定序数枚举中取每个非空纤维的最小指标。全图由有界公式构造。 -/
theorem co_ordinal_bounded_choice_l (K : M.Models KP) {A B R ν e : M.Domain}
    (ord : M.IsOrdinal ν) (bij : M.IsSetBijectionFromTo (kp_pair_l K) e ν B)
    (total : ∀ x, M.mem x A → ∃ y, M.mem y B ∧ Rd_entry_d x y R) :
    ∃ F, Fn0_d A B F ∧ M.MemberSubset F R := by
  let δ : Delta0BinarySchema 4 := {
    code := closedₛ .conj (rd_entry0_m (.bound 1) .newest (.bound 2)) <|
      Formula.existsMem (.bound 4) <| .conj (rd_entry0_m .newest (.bound 1) (.bound 4)) <|
      Formula.forallMem .newest <| Formula.forallMem (.bound 7) <|
      .imp (rd_entry0_m (.bound 1) .newest (.bound 6)) (.neg (rd_entry0_m (.bound 4) .newest (.bound 5)))
    delta0 := deltaₛ .conj (rd_entry0_delta_l ..) <| .existsMem _ <| .conj (rd_entry0_delta_l ..) <|
      .forallMem _ <| .forallMem _ <| .imp (rd_entry0_delta_l ..) (.neg (rd_entry0_delta_l ..)) }
  let ρ : Env M 4 := ⟨fun i => [R,e,ν,B].get i,fun _ => R⟩
  have read x y : δ.toBinarySchema.denote ρ x y ↔ Rd_entry_d x y R ∧
      ∃ i, M.mem i ν ∧ Rd_entry_d i y e ∧ ∀ j, M.mem j i → ∀ z, M.mem z B → Rd_entry_d j z e → ¬ Rd_entry_d x z R := by
    simp only [δ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_forallMem_iff,
      Formula.satisfies_conj_iff,Formula.satisfies_imp_iff,Formula.satisfies_neg_iff,rd_entry0_sat_l K.1]
    rfl
  obtain_dep ⟨F,fn,spec⟩ := co_bounded_graph_l K δ ρ (A := A) (B := B) (by
    intro x xA
    let ψ : Delta0UnarySchema 4 := {
      code := closedₛ Formula.existsMem (.bound 1) (.conj (rd_entry0_m (.bound 1) .newest (.bound 3))
        (rd_entry0_m (.bound 4) .newest (.bound 5)))
      delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) }
    let η : Env M 4 := ⟨fun i => [B,e,x,R].get i,fun _ => R⟩
    have sat i : ψ.toUnarySchema.denote η i ↔ ∃ y, M.mem y B ∧ Rd_entry_d i y e ∧ Rd_entry_d x y R := by
      simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l K.1]
      rfl
    obtain_dep ⟨U,u⟩ := KP.separation_exists_d K ψ η ν
    obtain_dep ⟨y,yB,xy⟩ := total x xA
    obtain_dep ⟨i,iν,iy⟩ := bij.2 y yB
    obtain_dep ⟨j,jU,min⟩ := ord.wellOrder.least U (fun k kU => ((u k).mp kU).1)
      ⟨i,(u i).mpr ⟨iν,(sat i).mpr ⟨y,yB,iy,xy⟩⟩⟩
    obtain_dep ⟨b,bB,jb,xb⟩ := (sat j).mp ((u j).mp jU).2
    have jν := ((u j).mp jU).1
    refine ⟨b,bB,(read x b).mpr ⟨xb,j,jν,jb,fun k kj c cB kc xc => ?_⟩⟩
    have kν := ord.transitive j jν k kj
    rcases min k ((u k).mpr ⟨kν,(sat k).mpr ⟨c,cB,kc,xc⟩⟩) with eq | jk
    · exact KP.mem_irrefl_d K j ((K.1.eq_of_same_members j k eq).symm ▸ kj)
    · exact KP.mem_irrefl_d K k (ord.wellOrder.linear.trans k kν j jν k kν kj jk)) (by
    intro x _ y z hy hz
    obtain_dep ⟨xy,i,iν,iy,mi⟩ := (read x y).mp hy
    obtain_dep ⟨xz,j,jν,jz,mj⟩ := (read x z).mp hz
    rcases ord.wellOrder.linear.compare i iν j jν with eq | ij | ji
    · exact bij.1.1.1.2 j y z ((K.1.eq_of_same_members i j eq) ▸ iy) jz
    · exact (mj i ij y (bij.1.1.output_mem_of_pairMember iy) iy xy).elim
    · exact (mi j ji z (bij.1.1.output_mem_of_pairMember jz) jz xz).elim)
  refine ⟨F,fn,fun p pF => ?_⟩
  obtain_dep ⟨x,_,y,_,tag⟩ := fn.1 p pF
  obtain_dep ⟨q,tag',qR⟩ := ((read x y).mp ((spec x y).mp ⟨p,tag,pF⟩).2).1
  exact kpair_unique_l M K.1 tag' tag ▸ qR

/-- 在 KP 内把注入自然数的旧图右移一位，给新末点留出零。 -/
theorem co_hartogs_omega_limit_l (K : M.Models KP) {ω κ : M.Domain}
    (hw : M.IsOmega ω) (hk : M.IsHartogsNumber (kp_pair_l K) κ ω) : M.IsLimitOrdinal κ := by
  let I := kp_pair_l K
  obtain_dep ⟨z,zero,zω⟩ := hw.1.1
  have empty := Structure.IsSequenceOfLength.empty I zero
  have zz : M.IsSetInjectionFromTo I z z ω :=
    ⟨⟨empty.2.1,empty.2.2,fun x zx => (zero x zx).elim⟩,fun _ _ _ ⟨p,_,pz⟩ _ => (zero p pz).elim⟩
  refine ⟨hk.1,⟨z,(hk.2 z empty.1).mpr ⟨z,zz⟩⟩,?_⟩
  intro a aκ
  obtain_dep ⟨s,os,sa⟩ := KP.ordinal_successor_l K (hk.1.mem aκ)
  obtain_dep ⟨f,ff⟩ := (hk.2 a (hk.1.mem aκ)).mp aκ
  let δ : Delta0BinarySchema 4 := {
    code := closedₛ .disj (.conj (Formula.extensionalEq (.bound 1) (.bound 2)) (Formula.extensionalEq .newest (.bound 3)))
      (Formula.existsMem (.bound 5) (.conj (rd_entry0_m (.bound 2) .newest (.bound 5)) (KP.succ0_m (.bound 1) .newest)))
    delta0 := deltaₛ .disj (.conj (.atom ..) (.atom ..)) (.existsMem _ (.conj (rd_entry0_delta_l ..) (KP.succ0_delta_l ..))) }
  let ρ : Env M 4 := ⟨fun i => [a,z,f,ω].get i,fun _ => z⟩
  have read x y : δ.toBinarySchema.denote ρ x y ↔ (x = a ∧ y = z) ∨
      ∃ n, M.mem n ω ∧ Rd_entry_d x n f ∧ M.SuccessorOf y n := by
    simp only [δ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_disj_iff,
      Formula.satisfies_conj_iff,Formula.satisfies_extensionalEq_iff_eq K.1,rd_entry0_sat_l K.1,KP.succ0_sat_l K.1]
    rfl
  have no x n (xn : Rd_entry_d x n f) (xa : x = a) : False :=
    KP.mem_irrefl_d K a (xa ▸ ff.1.input_mem_of_pairMember xn)
  obtain_dep ⟨g,gf,spec⟩ := co_bounded_graph_l K δ ρ (A := s) (B := ω) (by
    intro x xs
    rcases (sa x).mp xs with xa | eq
    · obtain_dep ⟨n,nω,xn⟩ := ff.1.2.2 x xa
      obtain_dep ⟨m,mn,mω⟩ := hw.1.2 n nω
      exact ⟨m,mω,(read x m).mpr (.inr ⟨n,nω,xn,mn⟩)⟩
    · exact ⟨z,zω,(read x z).mpr (.inl ⟨K.1.eq_of_same_members x a eq,rfl⟩)⟩) (by
    intro x _ y b hy hb
    rcases (read x y).mp hy with ⟨xa,rfl⟩ | ⟨n,_,xn,yn⟩ <;>
      rcases (read x b).mp hb with ⟨xa',rfl⟩ | ⟨m,_,xm,bm⟩
    · rfl
    · exact (no x m xm xa).elim
    · exact (no x n xn xa').elim
    · exact yn.eq K.1 ((ff.1.1.2 x m n xm xn) ▸ bm))
  refine ⟨s,(hk.2 s os).mpr ⟨g,fn0_function_l K gf,fun x y b xb yb => ?_⟩,sa.predecessor_mem⟩
  rcases (read x b).mp ((spec x b).mp xb).2 with ⟨xa,bz⟩ | ⟨n,nω,xn,bn⟩ <;>
    rcases (read y b).mp ((spec y b).mp yb).2 with ⟨ya,bz'⟩ | ⟨m,_,ym,bm⟩
  · exact xa.trans ya.symm
  · exact (zero m (bz ▸ bm.predecessor_mem)).elim
  · exact (zero n (bz' ▸ bn.predecessor_mem)).elim
  · have ob := (hw.isOrdinal K).mem nω
    exact ff.2 x y m ((bn.predecessor_eq K.1 ob bm) ▸ xn) ym

/-- 将条件的类树分支用于其序数子集，得到原统一化模式。 -/
theorem co_branch_uniform_l (K : M.Models KP) {κ : M.Domain} (lim : M.IsLimitOrdinal κ)
    (branch : Mb_branch_schema_d M κ) : Sc_uniform_schema_d M κ := by
  intro n φ ρ A sub total
  let ψ : Delta0BinarySchema 0 := {code := closedₛ Formula.extensionalEq (.bound 1) .newest,delta0 := deltaₛ .atom ..}
  let η : Env M 0 := ⟨Fin.elim0,fun _ => κ⟩
  have read x y : ψ.toBinarySchema.denote η x y ↔ x = y :=
    readₛ Formula.satisfies_extensionalEq_iff_eq K.1 ..
  obtain_dep ⟨e,ef,edge⟩ := co_bounded_graph_l K ψ η (A := A) (B := κ)
    (fun x hx => ⟨x,sub x hx,(read x x).mpr rfl⟩)
    (fun x _ y z xy xz => ((read x y).mp xy).symm.trans ((read x z).mp xz))
  have inj : M.IsSetInjectionFromTo (kp_pair_l K) e A κ :=
    ⟨fn0_function_l K ef,fun x y j xj yj =>
      ((read x j).mp ((edge x j).mp xj).2).trans ((read y j).mp ((edge y j).mp yj).2).symm⟩
  obtain_dep ⟨Y,F,ff,cert⟩ := cl_branch_collect_choice_l K lim branch φ ρ ⟨e,inj⟩ total
  exact ⟨F,Y,fn0_of_function_l K ff,cert⟩

end YesMetaZFC.SetTheory.Pmax
