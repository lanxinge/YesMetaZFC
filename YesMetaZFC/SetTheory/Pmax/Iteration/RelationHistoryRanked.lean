import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryReal
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryArchiveRank
import YesMetaZFC.SetTheory.Rank

/-! # 以固定秩域为界读回数字坏历史 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) in
set_predicate Il_real_rank0_d / il_real_rank0_m (D R β F) in M using hE :=
  ⟪Fn0_d(D,β,F) ∧ ∀ x ∈ D, ∀ y ∈ D, ∀ a ∈ β, ∀ b ∈ β,
    rd_entry0_sat_l(x,y,R) → rd_entry0_sat_l(x,a,F) → rd_entry0_sat_l(y,b,F) → a ∈ b⟫

theorem il_real_rank0_delta_l {n} (D R β F : Term n) : (il_real_rank0_m D R β F).IsDelta0 := by
  refine .conj (fn0_delta_l ..) ?_
  iterate 4 apply Formula.IsDelta0.forallMem
  exact .imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.mem _ _)))

/-- 实际秩图把任意内部非空子集送入同一秩域。在秩值像上取成员极小元即可。 -/
theorem Il_real_rank0_d.wf_l (kp : M.Models KP) {D R β F : M.Domain}
    (h : Il_real_rank0_d D R β F) : Wf_rel_d D R := by
  intro A sub ne
  let ρ : Env M 2 := ⟨Fin.cases A (fun _ => F),fun _ => A⟩
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m .newest (.bound 1) (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  obtain ⟨U,sep⟩ := KP.separation_exists_d kp φ ρ β
  have read a : M.mem a U ↔ M.mem a β ∧ ∃ x, M.mem x A ∧ Rd_entry_d x a F := by
    refine (sep a).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, φ,Formula.satisfies_existsMem_iff,rd_entry0_sat_l kp.1]
    rfl
  obtain ⟨x,xA⟩ := ne
  obtain ⟨r,rβ,xr⟩ := h.1.2.1 x (sub x xA)
  obtain ⟨a,aU,min⟩ := KP.mem_minimal_exists_d kp ⟨r,(read r).mpr ⟨rβ,x,xA,xr⟩⟩
  obtain ⟨aβ,y,yA,ya⟩ := (read a).mp aU
  refine ⟨y,yA,fun z zA zy => ?_⟩
  obtain ⟨b,bβ,zb⟩ := h.1.2.1 z (sub z zA)
  exact min b ((read b).mpr ⟨bβ,z,zA,zb⟩) (h.2 z (sub z zA) y (sub y yA) b bβ a aβ zy zb ya)

/-- 直接坍塌通过根检验的数字关系，并恢复根记录的全部列。 -/
theorem il_bad_root_ranked_read_l (kp : M.Models KP) (sep : Sep_schema_d M)
    {D R o β F : M.Domain} {v : Fin 22 → M.Domain} (oD : M.mem o D)
    (typed : ∀ i, M.mem (v i) D) (test : Il_bad_number_d (kp_pair_l kp) D R o v)
    (ext : Wc_ext_d D R) (rank : Il_real_rank0_d D R β F) :
    ∃ (B K p : M.Domain) (w : Fin 22 → M.Domain),
      Wc_iso_d D R B K ∧ Rd_entry_d o p K ∧ (∀ i, Rd_entry_d (v i) (w i) K) ∧
      Rt_tuple_d w p ∧ Il_bad_cols_d kp w := by
  obtain ⟨B,K,iso⟩ := wc_iso_exists_l kp sep (rank.wf_l kp) ext
  obtain ⟨p,_,op⟩ := iso.function.2.1 o oD
  obtain ⟨w,entries⟩ := Classical.axiomOfChoice (fun i : Fin 22 => iso.function.2.1 (v i) (typed i))
  have edge i := (entries i).2
  obtain ⟨record,history⟩ := (il_bad_real_check_l kp oD iso op edge).mp test
  exact ⟨B,K,p,w,iso,op,edge,record,history⟩

/-- 实码解出的数字关系坍塌后保留原实码及其实际根值。 -/
theorem Il_bad_real_d.ranked_read_l (kp : M.Models KP) (sep : Sep_schema_d M)
    {ω b D R o β F : M.Domain} {v : Fin 22 → M.Domain}
    (test : Il_bad_real_d (kp_pair_l kp) ω b D R o v)
    (ext : Wc_ext_d D R) (rank : Il_real_rank0_d D R β F) :
    ∃ (B K p : M.Domain) (w : Fin 22 → M.Domain),
      Wc_iso_d D R B K ∧ Rd_entry_d o p K ∧ (∀ i, Rd_entry_d (v i) (w i) K) ∧
      Rc_read_d (kp_pair_l kp) ω b p ∧ Rt_tuple_d w p ∧ Il_bad_cols_d kp w := by
  obtain ⟨binary,read,oD,zero,typed,sat⟩ := test
  have dω : M.MemberSubset D ω := by
    obtain ⟨U,rel,_,diag,_,_⟩ := read
    exact fun i h => (rel.2 i i ((diag i).mp h)).1
  obtain ⟨B,K,p,w,iso,op,edge,record,history⟩ := il_bad_root_ranked_read_l kp sep oD typed sat ext rank
  exact ⟨B,K,p,w,iso,op,edge,⟨binary,o,D,R,B,K,dω o oD,zero,read,iso,op⟩,record,history⟩

variable (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 对落在原秩层中的关系实现，替换收集每个值的实际序数秩。 -/
theorem il_real_rank_exists_l {D R ν V f : M.Domain} (rank : V_d I ν V)
    (fn : M.IsSetFunctionFromTo I f D V)
    (rel : ∀ x y a b, Rd_entry_d x y R → Rd_entry_d x a f → Rd_entry_d y b f → M.mem a b) :
    ∃ F, Il_real_rank0_d D R ν F := by
  let ρ : Env M 1 := ⟨fun _ => f,fun _ => f⟩
  let φ : BinarySchema 1 := {code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
    (rk_m (𝒞 := kpair_convention_l) .newest (.bound 1)))}
  have spec x a : φ.denote ρ x a ↔ ∃ v, Rd_entry_d x v f ∧ Rk_d I v a := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1,rk_sat_l I Z.1]
    rfl
  obtain ⟨F,ff,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := D) (target := ν)
    (fun x hx => by
      obtain ⟨v,_,xv⟩ := fn.2.2 x hx
      obtain ⟨a,ra⟩ := ZF.rk_exists_l I Z v
      exact ⟨a,(spec x a).mpr ⟨v,xv,ra⟩⟩)
    (fun x _ a b xa xb => by
      obtain ⟨v,xv,ra⟩ := (spec x a).mp xa
      obtain ⟨w,xw,rb⟩ := (spec x b).mp xb
      exact rk_unique_l I Z.1 ra (fn.1.2 x w v xw xv ▸ rb))
    (fun x a _ xa => by
      obtain ⟨v,xv,ra⟩ := (spec x a).mp xa
      exact (ZF.rk_mem_l I Z ra rank).mp (fn.output_mem_of_pairMember xv))
  refine ⟨F,fn0_of_function_l kp ff,fun x _ y _ a _ b _ xy xa yb => ?_⟩
  obtain ⟨v,xv,ra⟩ := (spec x a).mp ((read x a).mp xa).2
  obtain ⟨w,yw,rb⟩ := (spec y b).mp ((read y b).mp yb).2
  exact ZF.rk_member_l I Z ra rb (rel x y v w xy xv yw)

variable (ZC : M.Models ZFC)
local notation "Z'" => ZFC.models_zf_l ZC
local notation "kp'" => ZF.modelsKP (ZFC.models_zf_l ZC)
local notation "I'" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))

/-- 输入列在指定极限秩层时，输出实数附有同一固定序数内的实际下降秩。
    通过可数副本返回原层的成员嵌入赋秩。 -/
theorem il_bad_history_ranked_real_l {ω A ν V : M.Domain} (hw : M.IsOmega ω)
    (trA : M.TransitiveSet A) (sizeA : M.CardinalLessOrEqual I' A ω) (aV : M.MemberSubset A V)
    (lim : M.IsLimitOrdinal ν) (rank : V_d I' ν V)
    {v : Fin 22 → M.Domain} (vV : ∀ i, M.mem (v i) V) (hist : Il_bad_cols_d kp' v) :
    ∃ (b p B D R F o g : M.Domain) (w s : Fin 22 → M.Domain),
      M.CardinalLessOrEqual I' B ω ∧ M.MemberSubset A B ∧ Rc_read_d I' ω b p ∧
      Wc_iso_d D R B F ∧ Rd_entry_d o p F ∧ Rt_tuple_d w p ∧ Il_bad_cols_d kp' w ∧
      (∀ i, Rd_entry_d (s i) (w i) F) ∧ (∀ i, M.mem (v i) A → w i = v i) ∧
      Il_bad_real_d I' ω b D R o s ∧ Wc_ext_d D R ∧ Il_real_rank0_d D R ν g := by
  obtain ⟨p,code⟩ := rt_tuple_exists_l kp' v
  have pV := rt_tuple_rank_l Z' lim rank vV code
  obtain ⟨b,p',B,D,R,F,o,j,w,s,sz,sub,real,iso,op,tup,check,entry,fixed,test,inj,mem⟩ :=
    il_bad_history_real_l ZC hw (v_transitive_l I' rank) trA sizeA aV vV pV code hist
  obtain ⟨f,fn,read⟩ := ZF.exists_compositionFunction Z' I' (fn0_function_l kp' iso.function) inj.1
  have rel x y a b (xy : Rd_entry_d x y R) (xa : Rd_entry_d x a f) (yb : Rd_entry_d y b f) : M.mem a b := by
    obtain ⟨_,u,xu,ua⟩ := (read x a).mp xa
    obtain ⟨_,v,yv,vb⟩ := (read y b).mp yb
    have x' := iso.function.bound_l xu
    have y' := iso.function.bound_l yv
    exact (mem u v a b ua vb).mp ((iso.member x x'.1 y y'.1 u x'.2 v y'.2 xu yv).mp xy)
  obtain ⟨g,hg⟩ := il_real_rank_exists_l Z' rank fn rel
  exact ⟨b,p',B,D,R,F,o,g,w,s,sz,sub,real,iso,op,tup,check,entry,fixed,test,iso.extensional_l Z'.1,hg⟩

end YesMetaZFC.SetTheory.Pmax
