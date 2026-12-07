import YesMetaZFC.SetTheory.Descriptive.Coding.RealSequence
import YesMetaZFC.SetTheory.HereditaryPairBound
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed

/-! # 相对公式沿原实参数载荷的有界读取 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}

set_predicate Kq_pair_d / kq_pair_m (L J a b k) in M :=
  ⟪∃ p ∈ L, kpair0_sat_l(p,a,b) ∧ rd_entry0_sat_l(p,k,J)⟫

theorem kq_pair_delta_l {n} (L J a b k : Term n) : (kq_pair_m L J a b k).IsDelta0 :=
  .existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))

variable (hE : Extensional M) in
/-- 将两次原序数配对换成同一张自然数表上的查找，保留 R 区所用的二值载荷。 -/
set_predicate Kq_pack_d / kq_pack_m (ω B L J n s b) in M using hE :=
  ⟪bc_binary_sat_l(ω,b) ∧ ∀ k ∈ ω,
    ((∃ v ∈ ω, KP.succ0_sat_l(v,k) ∧ rd_entry0_sat_l(k,v,b)) ↔
      ∃ i ∈ n, ∃ r ∈ B, ∃ j ∈ ω, ∃ y ∈ ω, ∃ l ∈ ω,
        rd_entry0_sat_l(i,r,s) ∧ rd_entry0_sat_l(j,y,r) ∧ Kq_pair_d(L,J,j,y,l) ∧ Kq_pair_d(L,J,i,l,k))⟫

theorem kq_pack_delta_l {n} (ω B L J k s b : Term n) : (kq_pack_m ω B L J k s b).IsDelta0 := by
  refine .conj (bc_binary_delta_l ..) (.forallMem _ (.iff ?_ ?_))
  · exact .existsMem _ (.conj (KP.succ0_delta_l ..) (rd_entry0_delta_l ..))
  · refine .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ ?_))))
    exact .conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (kq_pair_delta_l ..) (kq_pair_delta_l ..)))

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 固定算术表的图和每个条目都是原模型中的实际集合。 -/
theorem kq_pair_table_l {ω : M.Domain} (hw : M.IsOmega ω) :
    ∃ L J, M.IsCartesianProduct I L ω ω ∧ M.IsSetFunctionFromTo I J L ω ∧
      ∀ a b k, Kq_pair_d L J a b k ↔ M.mem a ω ∧ M.mem b ω ∧ Oc_pair_d I a b k := by
  obtain_dep ⟨L,prod⟩ := ZF.exists_cartesianProduct Z I ω ω
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => ω⟩
  let φ : BinarySchema 0 := {code := closedₛ .existsE (.existsE (.conj
    (kpair0_m (.bound 3) (.bound 1) .newest) (oc_pair_m (𝒞 := kpair_convention_l) (.bound 1) .newest (.bound 2))))}
  have sat p k : φ.denote ρ p k ↔ ∃ a b, KPair_d M p a b ∧ Oc_pair_d I a b k := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,kpair0_sat_l Z.1,
      oc_pair_sat_l I Z.1]
    rfl
  obtain_dep ⟨J,fn,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := L) (target := ω)
    (fun p hp => by
      obtain_dep ⟨a,ha,b,hb,ab⟩ := (prod p).mp hp
      obtain_dep ⟨k,hk⟩ := oc_pair_exists_l I Z ((hw.isOrdinal kp).mem ha) ((hw.isOrdinal kp).mem hb)
      exact ⟨k,(sat p k).mpr ⟨a,b,ab,hk⟩⟩)
    (fun p _ k k' h h' => by
      obtain_dep ⟨a,b,pab,ab⟩ := (sat p k).mp h
      obtain_dep ⟨c,d,pcd,cd⟩ := (sat p k').mp h'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pab pcd
      exact oc_pair_unique_l I Z ab cd)
    (fun p k hp h => by
      obtain_dep ⟨a,b,pab,ab⟩ := (sat p k).mp h
      obtain_dep ⟨c,hc,d,hd,pcd⟩ := (prod p).mp hp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pab pcd
      exact oc_pair_natural_l I Z hw hc hd ab)
  refine ⟨L,J,prod,fn,fun a b k => ⟨?_,?_⟩⟩
  · rintro ⟨p,pl,pab,pk⟩
    obtain_dep ⟨c,hc,d,hd,pcd⟩ := (prod p).mp pl
    obtain_dep ⟨e,f,pef,ef⟩ := (sat p k).mp ((read p k).mp pk).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pab pcd
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pab pef
    exact ⟨hc,hd,ef⟩
  · rintro ⟨ha,hb,ab⟩
    obtain_dep ⟨p,pab⟩ := (I).total a b
    have pl := (prod p).mpr ⟨a,ha,b,hb,pab⟩
    exact ⟨p,pl,pab,(read p k).mpr ⟨pl,(sat p k).mpr ⟨a,b,pab,ab⟩⟩⟩

theorem kq_pack_iff_l {ω B L J n s b : M.Domain}
    (table : ∀ a b k, Kq_pair_d L J a b k ↔ M.mem a ω ∧ M.mem b ω ∧ Oc_pair_d I a b k)
    (fn : M.IsSetFunctionFromTo I s n B) (reals : ∀ r, M.mem r B → Fn0_d ω ω r) :
    Kq_pack_d ω B L J n s b ↔ Rs_pack_d I ω s b := by
  have test k :
      (∃ i, M.mem i n ∧ ∃ r, M.mem r B ∧ ∃ j, M.mem j ω ∧ ∃ y, M.mem y ω ∧ ∃ l, M.mem l ω ∧
        Rd_entry_d i r s ∧ Rd_entry_d j y r ∧ Kq_pair_d L J j y l ∧ Kq_pair_d L J i l k) ↔
      ∃ i, M.mem i ω ∧ ∃ l, M.mem l ω ∧ Oc_pair_d I i l k ∧ Rs_cell_d I s i l := by
    constructor
    · rintro ⟨i,_,r,_,j,_,y,_,l,lw,ir,jy,jyl,ilk⟩
      obtain_dep ⟨iw,_,pair⟩ := (table i l k).mp ilk
      exact_pack ⟨i,iw,l,lw,pair,r,j,y,ir,jy,((table j y l).mp jyl).2.2⟩
    · rintro ⟨i,iw,l,lw,il,r,j,y,ir,jy,jyl⟩
      have rb := fn.output_mem_of_pairMember ir
      obtain_dep ⟨jw,yw⟩ := (reals r rb).bound_l jy
      exact_pack ⟨i,fn.input_mem_of_pairMember ir,r,rb,j,jw,y,yw,l,lw,ir,jy,
        (table j y l).mpr ⟨jw,yw,jyl⟩,(table i l k).mpr ⟨iw,lw,il⟩⟩
  constructor
  · rintro ⟨bin,read⟩
    refine ⟨bin,fun k => ⟨?_,?_⟩⟩
    · rintro ⟨v,succ,entry⟩
      obtain_dep ⟨kw,vw⟩ := bin.1.bound_l entry
      exact ⟨kw,(test k).mp ((read k kw).mp ⟨v,vw,succ,entry⟩)⟩
    · rintro ⟨kw,h⟩
      obtain_dep ⟨v,_,succ,entry⟩ := (read k kw).mpr ((test k).mpr h)
      exact ⟨v,succ,entry⟩
  · rintro ⟨bin,read⟩
    exact ⟨bin,fun k kw => ⟨fun ⟨v,_,succ,entry⟩ => (test k).mpr ((read k).mp ⟨v,succ,entry⟩).2,
      fun h => by
        obtain_dep ⟨v,succ,entry⟩ := (read k).mpr ⟨kw,(test k).mp h⟩
        exact ⟨v,(bin.1.bound_l entry).2,succ,entry⟩⟩⟩

/-- 任一在源中实际存在的自然数表由初等图逐点固定。 -/
theorem kq_pair_fixed_l {ω X c R Y d S j L J : M.Domain}
    (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    (wX : M.mem ω X) (lX : M.mem L X) (jX : M.mem J X)
    (prod : M.IsCartesianProduct I L ω ω) (fn : M.IsSetFunctionFromTo I J L ω) :
    Rd_entry_d L L j ∧ Rd_entry_d J J j := by
  have ww := map.omega_l I Z hw trX trY src dst wX
  have nat := map.natural_l Z hw trX trY src dst wX
  have fix p (pl : M.mem p L) : Rd_entry_d p p j := by
    obtain_dep ⟨a,aw,b,bw,code⟩ := (prod p).mp pl
    exact map.fixed_pair_l Z hw trX trY src dst (trX L lX p pl) code (nat a aw) (nat b bw)
  obtain_dep ⟨L',_,ll⟩ := map.1.1.2.2 L lX
  have read : ∀ p, M.mem p L' → ∃ a b, M.mem a ω ∧ M.mem b ω ∧ KPair_d M p a b := by
    let φ : Formula 1 2 := Formula.forallMem (.bound 1) (Formula.existsMem (.bound 1)
      (Formula.existsMem (.bound 2) (kpair0_m (.bound 2) (.bound 1) .newest)))
    let ρ (p : M.Domain) : Env M 2 := ⟨Fin.cases ω (fun _ => p),fun _ => ω⟩
    have sat p : Formula.satisfies (ρ p) φ ↔ ∀ q, M.mem q p → ∃ a b, M.mem a ω ∧ M.mem b ω ∧ KPair_d M q a b := by
      simp only [schema_read, φ,Formula.satisfies_forallMem_iff,Formula.satisfies_existsMem_iff,kpair0_sat_l Z.1]
      exact forall_congr' fun q => forall_congr' fun h =>
        ⟨fun ⟨a,aw,b,bw,h⟩ => ⟨a,b,aw,bw,h⟩,fun ⟨a,b,aw,bw,h⟩ => ⟨a,aw,b,bw,h⟩⟩
    have move := smap_delta_l I Z hw trX trY src dst map φ (by decide)
      (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))) (ρ L) (ρ L') (Fin.cases ww (fun _ => ll))
    exact (sat L').mp (move.mp ((sat L).mpr (fun p hp => by
      obtain_dep ⟨a,aw,b,bw,h⟩ := (prod p).mp hp
      exact ⟨a,b,aw,bw,h⟩)))
  have eq := Z.1.eq_of_same_members L L' fun p =>
    ⟨fun hp => (map.member_l I Z hw src dst (fix p hp) ll).mp hp,
     fun hp => by
       obtain_dep ⟨a,b,aw,bw,code⟩ := read p hp
       exact (prod p).mpr ⟨a,aw,b,bw,code⟩⟩
  have ll' : Rd_entry_d L L j := eq.symm ▸ ll
  exact ⟨ll',map.fixed_function_l Z hw trX trY src dst ll' fix wX jX (fn0_of_function_l kp fn)
    (fun _ y h => nat y (fn.output_mem_of_pairMember h))⟩

end YesMetaZFC.SetTheory.Pmax
