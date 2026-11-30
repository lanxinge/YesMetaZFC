import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureCommonTests

/-! # 候选测试沿全部前缀闭合 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Rq_prefix_hit_d / rq_prefix_hit_m (P U_t K₀ F t v) in M :=
  ⟪∀ r ∈ K₀, r ⊆ t → ∀ l k D, Fn0_d(l,U_t,r) → KP.succ0_sat_l(l,k) →
    rd_entry0_sat_l(r,D,F) → ∃ u ∈ D, Fn0_d(k,P,u) ∧ u ⊆ v⟫

include Z in
/-- 缩短两个分量后，较早的测试仍由同一个支撑前缀见证。 -/
theorem Rq_prefix_hit_d.restrict_l {ω P U_t K₀ F t v s u n : M.Domain}
    (hw : M.IsOmega ω) (nw : M.mem n ω) (fs : Fn0_d n U_t s)
    (fu : M.IsSetFunctionFromTo I u n P) (vf : M.IsSetFunction I v)
    (st : M.MemberSubset s t) (uv : M.IsRestrictionOf I u v n)
    (hit : Rq_prefix_hit_d P U_t K₀ F t v) : Rq_prefix_hit_d P U_t K₀ F s u := by
  let kp := ZF.modelsKP Z
  intro r rK rs l k D fr suc rd
  obtain ⟨U,_,kU⟩ := fr.2.1 k suc.predecessor_mem
  have kn := (fs.bound_l (kU.elim fun a h => ⟨a,h.1,rs a h.2⟩)).1
  obtain ⟨p,pD,fp,pv⟩ := hit r rK (fun a h => st a (rs a h)) l k D fr suc rd
  have pf := fn0_function_l kp fp
  exact ⟨p,pD,fp,ds_prefix_mono_l I pf fu.1 ((ds_restrict_iff_l I pf vf).mpr pv) uv
    (((hw.isOrdinal kp).mem nw).transitive.memberSubset kn)⟩

private set_predicate Rq_prefix_pull_d / rq_prefix_pull_m (P U_t F t X U k E) in M :=
  ⟪E ∈ U ∧ ∃ l r D, Fn0_d(l,U_t,r) ∧ KP.succ0_sat_l(l,k) ∧ r ⊆ t ∧
    rd_entry0_sat_l(r,D,F) ∧ ∀ v, v ∈ E ↔ v ∈ X ∧ ∃ u ∈ D, Fn0_d(k,P,u) ∧ u ⊆ v⟫

include Z in
theorem Rq_common_table_d.row_at_l {ω P Q T x B G U_t K K₀ C F t D m n U : M.Domain}
    (c : Rq_common_table_d Z ω P Q T x B G U_t K K₀ C F)
    (hw : M.IsOmega ω) (mw : M.mem m ω) (ft : Fn0_d m U_t t) (s : M.SuccessorOf m n)
    (nU : Rd_entry_d n U t) (td : Rd_entry_d t D F) :
    M.mem D U ∧ ∀ v, M.mem v D → Fn0_d n P v ∧
      ∀ N, M.mem N B → M.MemberSubset t N → ∀ A R,
        Rd_entry_d N A G → Rd_entry_d n R A → M.mem v R := by
  let kp := ZF.modelsKP Z
  obtain ⟨l,k,V,X,E,ft',s',kV,xx,_,du,law⟩ := c.row t D td
  have e := (fn0_function_l kp ft').2.1.eq Z.1 (fn0_function_l kp ft).2.1
  subst l
  have nk := hw.transitive kp m mw n s.predecessor_mem
  have e := s.predecessor_eq Z.1 ((hw.isOrdinal kp).mem nk) s'
  subst k
  have e := (fn0_function_l kp ft).1.2 n V U kV nU
  subst V
  exact ⟨du,fun v vd => ⟨(xx v).mp ((law v).mp vd).1,((law v).mp vd).2.2⟩⟩

/-- 固定实际候选 t，沿每个较短候选的投影把共同测试拉回最后一维。
    只需在最后一维对内部有限列取交。 -/
theorem Rq_common_table_d.prefix_large_l (CM : M.Models ZFC)
    {ω P Q T x B G U_t L K K₀ C F t m n U X : M.Domain}
    (c : Rq_common_table_d Z ω P Q T x B G U_t K K₀ C F)
    (hw : M.IsOmega ω) (words : Fseq_space_d I ω U_t L) (tree : Tree_d L K)
    (cand : Rq_candidate_d ω P Q T x t) (tk : M.mem t K)
    (mw : M.mem m ω) (ft : Fn0_d m U_t t) (s : M.SuccessorOf m n)
    (nU : Rd_entry_d n U t) (xx : Rq_words_d n P X)
    (u : FilterZF.IsFilter_d (ℳ := M) X U) :
    ∃ D, M.mem D U ∧ ∀ v, M.mem v D ↔ M.mem v X ∧ Rq_prefix_hit_d P U_t K₀ F t v := by
  let kp := ZF.modelsKP Z
  have nw := hw.transitive kp m mw n s.predecessor_mem
  have tf := fn0_function_l kp ft
  have short k (km : M.mem k m) : M.MemberSubset k n :=
    ((s k).mp km).elim ((hw.isOrdinal kp).mem nw).transitive.memberSubset
      (fun e y hy => (e y).mp hy)
  let ρ : Env M 6 := ⟨fun i => [U,X,t,F,U_t,P].get i,fun _ => n⟩
  let φ : BinarySchema 6 := {code := closedₛ (rq_prefix_pull_m (.bound 7) (.bound 6) (.bound 5)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat k E : φ.denote ρ k E ↔ Rq_prefix_pull_d P U_t F t X U k E := readₛ rq_prefix_pull_sat_l Z.1 ..
  obtain ⟨H,J,jf,table⟩ := ZFC.collect_choice_l I CM φ ρ m (fun k km => by
    have kw := hw.transitive kp m mw k km
    obtain ⟨l,b,lw⟩ := hw.1.2 k kw
    have lm : M.MemberSubset l m := fun i il => ((b i).mp il).elim
      (fun ik => ((hw.isOrdinal kp).mem mw).transitive k km i ik) (fun e => (Z.1.eq_of_same_members i k e).symm ▸ km)
    obtain ⟨r,cut⟩ := ZF.exists_restriction Z I t l
    have rf := cut.isSetFunctionFromTo tf lm
    have fr := fn0_of_function_l kp rf
    have rt := (ds_restrict_iff_l I rf tf.1).mp cut
    obtain ⟨V,_,kV⟩ := rf.2.2 k b.predecessor_mem
    have ne : ∃ p, M.mem p r := kV.elim fun p h => ⟨p,h.2⟩
    have rk := tree.2 t tk r ((words r).mpr ⟨l,lw,rf⟩) rt
    obtain ⟨D,_,rd⟩ := c.function.2.2 r ((c.domain r).mpr ⟨rk,ne⟩)
    obtain ⟨dV,dx⟩ := c.row_at_l Z hw lw fr b kV rd
    have kV' := (cut.2 k V |>.mp kV).2
    obtain ⟨Y,W,yy,ww,proj⟩ := cand.2 k n V U kV' nU (short k km)
    have eq := Z.1.eq_of_same_members W X fun v => (ww v).trans (xx v).symm
    subst W
    obtain ⟨E,law,eu⟩ := proj D (fun v vd => (yy v).mpr (dx v vd).1)
    exact ⟨E,(sat k E).mpr ⟨eu.mp dV,l,r,D,fr,b,rt,rd,fun v =>
      (law v).trans (and_congr_right fun _ => exists_congr fun a => and_congr_right fun ad =>
        ⟨fun av => ⟨(dx a ad).1,av⟩,And.right⟩)⟩⟩)
  have read {k E} (ke : Rd_entry_d k E J) := (sat k E).mp (table k E ke)
  have all : Fn0_d m U J := fn0_of_function_l kp ⟨jf.1,jf.2.1,fun k km =>
    (jf.2.2 k km).imp fun E h => ⟨(read h.2).1,h.2⟩⟩
  obtain ⟨A,aU,sub⟩ := FilterZF.finite_meet_l Z hw u.base_l m mw J all
  let ξ : Env M 5 := ⟨fun i => [t,F,K₀,U_t,P].get i,fun _ => n⟩
  let ψ : UnarySchema 5 := {code := closedₛ rq_prefix_hit_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  obtain ⟨D,sep⟩ := ZF.separation_exists_d Z ψ ξ X
  have val v : M.mem v D ↔ M.mem v X ∧ Rq_prefix_hit_d P U_t K₀ F t v :=
    (sep v).trans (and_congr_right fun _ => readₛ rq_prefix_hit_sat_l Z.1 (ξ.push v) ..)
  refine ⟨D,u.2.2.1 A D aU (fun v va => (val v).mpr ⟨u.1 A aU v va,?_⟩)
    (fun v vd => ((val v).mp vd).1),val⟩
  intro r _ rt l k S fr b rs
  have rf := fn0_function_l kp fr
  obtain ⟨V,_,kV⟩ := rf.2.2 k b.predecessor_mem
  have km := tf.input_mem_of_pairMember (kV.elim fun p h => ⟨p,h.1,rt p h.2⟩)
  obtain ⟨E,_,ke⟩ := jf.2.2 k km
  obtain ⟨l',r',S',fr',b',rt',rs',law⟩ := (read ke).2
  have eq := b'.eq Z.1 b
  subst l'
  have eq := ((ds_restrict_iff_l I (fn0_function_l kp fr') tf.1).mpr rt').eq Z.1
    ((ds_restrict_iff_l I rf tf.1).mpr rt)
  subst r'
  have eq := c.function.1.2 r S' S rs' rs
  exact eq ▸ ((law v).mp (sub k E km ke v va)).2

end YesMetaZFC.SetTheory.LargeCardinal
