import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedTagSections

/-! # 通常实数投影与可数完备测度塔的双向识别 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Td_section_test_d / td_section_test_m (ω P Q D x N n E) in M :=
  ⟪∃ U X s, rd_entry0_sat_l(n,U,N) ∧ E ∈ U ∧
    (∀ v, v ∈ X ↔ Fn0_d(n,P,v)) ∧ Fn0_d(n,ω,s) ∧ s ⊆ x ∧ Td_tag_section_d(n,Q,X,D,s,E)⟫

/-- 整塔来自一个固定池，且所有维数的实际截面均为测度一。 -/
def Td_measured_projection_d (ω P Q D U_t x : M.Domain) : Prop :=
  ∃ N, Fn0_d ω U_t N ∧ (∀ n, M.mem n ω → ∃ E, Td_section_test_d ω P Q D x N n E) ∧
    Td_coherent_tower_d P N ∧
    ∀ C E, Fn0_d ω C E →
      (∀ n Q, Rd_entry_d n Q E → ∃ U, Rd_entry_d n U N ∧ M.mem Q U) →
      ∃ b, Fn0_d ω P b ∧ ∀ n Q, Rd_entry_d n Q E →
        ∃ r, M.mem r Q ∧ Fn0_d n P r ∧ M.MemberSubset r b

/-- 任一候选完备塔均给出实际枝。选择只用于在所有内部有限维数上收集截面。 -/
theorem Td_measured_projection_d.branch_l (CM : M.Models ZFC)
    {ω P Q F D U_t x : M.Domain} (h : Td_measured_projection_d ω P Q D U_t x)
    (hw : M.IsOmega ω) (pair : M.IsCartesianProduct I Q ω P) (words : Fseq_space_d I ω Q F)
    (fx : Fn0_d ω ω x) : Tp_projection_d I ω ω Q F D x := by
  let kp := ZF.modelsKP Z
  obtain ⟨N,_,sections,_,complete⟩ := h
  let ρ : Env M 6 := ⟨fun i => [N,x,D,Q,P,ω].get i,fun _ => x⟩
  let φ : BinarySchema 6 := {code := closedₛ (td_section_test_m (.bound 7) (.bound 6) (.bound 5)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat n E : φ.denote ρ n E ↔ Td_section_test_d ω P Q D x N n E := readₛ td_section_test_sat_l Z.1 ..
  obtain ⟨C,E,fn,read⟩ := ZFC.collect_choice_l I CM φ ρ ω (fun n nw => by
    obtain ⟨R,hR⟩ := sections n nw
    exact ⟨R,(sat n R).mpr hR⟩)
  have hit n R (nR : Rd_entry_d n R E) := (sat n R).mp (read n R nR)
  obtain ⟨b,fb,thread⟩ := complete C E (fn0_of_function_l kp fn) (fun n R nR => by
    obtain ⟨U,_,_,nU,rU,_⟩ := hit n R nR
    exact ⟨U,nU,rU⟩)
  obtain ⟨q,fq,zip⟩ := td_zip_exists_l Z pair fx fb
  have qf := fn0_function_l kp fq
  refine ⟨q,qf,(tree_branch_l I Z hw words qf).mpr ?_,⟨fn0_function_l kp fx,fun i u => ?_⟩⟩
  · intro n nw
    obtain ⟨R,_,nR⟩ := fn.2.2 n nw
    obtain ⟨U,X,s,_,_,_,fs,sx,sec⟩ := hit n R nR
    obtain ⟨v,vR,fv,vb⟩ := thread n R nR
    obtain ⟨_,r,rD,fr,sr⟩ := (sec v).mp vR
    have sub := (Td_zip_d.subset_l Z fs fv fr sr zip).mpr ⟨sx,vb⟩
    exact ⟨r,rD,(ds_restrict_iff_l I (fn0_function_l kp fr) qf.1).mpr sub⟩
  · constructor
    · intro iu
      obtain ⟨v,_,iv⟩ := fb.2.1 i (fx.bound_l iu).1
      obtain ⟨p,c⟩ := (I).total u v
      exact ⟨p,v,(zip i p).mpr ⟨u,v,iu,iv,c⟩,c⟩
    · rintro ⟨p,v,ip,c⟩
      obtain ⟨u',v',iu',iv',c'⟩ := (zip i p).mp ip
      exact (kpair_injective_l M c' c).1 ▸ iu'

private theorem td_tag_columns_l
    {ω A V T F w x h k : M.Domain} {μ : Td_mark_context_m M} {p : Td_sync_tables_m M}
    (sync : Td_sync_tree_d Z ω μ p A V F T) (fw : M.IsSetFunctionFromTo I w ω V)
    (cols : Td_sync_columns_d Z ω μ.Y w x h k) :
    ∃ t, M.IsSetFunctionFromTo I t ω A ∧ Td_zip_d x t w := by
  obtain ⟨d,e,fd,fe,law⟩ := cl_pair_maps_l Z sync.alphabet
  obtain ⟨y,fy,wy⟩ := ZF.fseq_compose_l I Z fd fw
  obtain ⟨t,ft,wt⟩ := ZF.fseq_compose_l I Z fe fw
  have zip := td_zip_of_recode_l Z sync.alphabet fd fe law fw wy wt
  have into {i a} (ia : Rd_entry_d i a y) : Rd_entry_d i a x := by
    obtain ⟨b,_,ib⟩ := ft.2.2 i (fy.input_mem_of_pairMember ia)
    obtain ⟨c,ab⟩ := (I).total a b
    have ic := (zip i c).mpr ⟨a,b,ia,ib,ab⟩
    obtain ⟨a',_,b',hb,ab'⟩ := (sync.alphabet c).mp (fw.output_mem_of_pairMember ic)
    have bA := (kpair_injective_l M ab' ab).2 ▸ hb
    obtain ⟨u,_,v,_,uv⟩ := (sync.aux b).mp bA
    exact ((cols.rows i a u v).mp ⟨c,b,ic,ab,uv⟩).1
  have same := fy.1.1.eq_of_pairMember_iff Z.1 cols.real.1.1 (fun i a => ⟨into,fun ia => by
    obtain ⟨b,_,ib⟩ := fy.2.2 i (cols.real.input_mem_of_pairMember ia)
    exact cols.real.1.2 i b a (into ib) ia ▸ ib⟩)
  exact ⟨t,ft,same ▸ zip⟩

/-- 由通常投影恢复的同步枝，沿其标记和辅助列产生同一池中的真实集中完备塔。 -/
theorem Td_fiber_product_d.represent_l (CM : M.Models ZFC)
    {ω χ o A B V P Q H J γ T F F₀ Gₘ U₀ Uₚ S L' C G P_f F_f T_f D g K G_t U_t x : M.Domain}
    {μ : Td_mark_context_m M} {p : Td_sync_tables_m M}
    (prod : Td_fiber_product_d Z ω o μ.Y V B H F₀ T G Gₘ U₀ P_f F_f T_f)
    (sync : Td_sync_tree_d Z ω μ p A V F₀ T)
    (mark : Td_mark_tree_d Z ω μ.F μ.L μ.Y μ.B μ.T) (hw : M.IsOmega ω)
    (empty : ∀ y, ¬ M.mem y o)
    (fiber : Td_fiber_table_d Z o μ.Y J B H γ μ.T Gₘ U₀ C G)
    (old : Td_measure_pool_d Z ω χ o L' μ.Y J B γ S Gₘ U₀ Uₚ)
    (tags : Td_tag_measure_pool_d Z ω o μ.Y A B P μ.T Gₘ U₀ K G_t U_t)
    (bp : M.IsCartesianProduct I P_f V B) (tp : M.IsCartesianProduct I P A B)
    (qp : M.IsCartesianProduct I Q ω P)
    (space : Fseq_space_d I ω P_f F_f) (words : Fseq_space_d I ω Q F) (raw : Fseq_space_d I ω B H)
    (bij : M.IsSetBijectionFromTo I g P_f Q)
    (law : ∀ u v, Rd_entry_d u v g ↔ M.mem u P_f ∧ ∃ x t a l r,
      KPair_d M l x t ∧ KPair_d M u l a ∧ KPair_d M r t a ∧ KPair_d M v x r)
    (pull : Tr_pull_d I g F_f D T_f) (fx : Fn0_d ω ω x) :
    Tp_projection_d I ω ω Q F D x ↔ Td_measured_projection_d ω P Q D U_t x := by
  let kp := ZF.modelsKP Z
  refine ⟨?_,fun h => h.branch_l Z CM hw qp words fx⟩
  intro hx
  have assoc u v (uv : Rd_entry_d u v g) := ((law u v).mp uv).2
  obtain ⟨w,h,k,fw,wp,cols,complete⟩ :=
    (prod.projection_l Z sync hw bp space words bij assoc pull).mp hx
  obtain ⟨t,ft,xt⟩ := td_tag_columns_l Z sync fw cols
  have hm := cols.mark_branch_l Z mark hw ((sync.branch_iff_l Z hw fw).mp wp)
  obtain ⟨N,fn,rows,coherent,threads⟩ := tags.tower_l Z CM old empty hw mark.words raw tp cols.mark hm
    (fn0_of_function_l kp ft) complete
  refine ⟨N,fn,?_,coherent,threads⟩
  intro n nw
  obtain ⟨U,_,nU⟩ := fn.2.1 n nw
  obtain ⟨_,v,s,t₀,st,sh,tt,kU⟩ := (rows n U).mp nU
  have fs := fn0_function_l kp st.2.1
  have sT := hm s ((mark.words s).mpr ⟨n,nw,fs⟩) sh
  obtain ⟨R,_,sR⟩ := fiber.function.2.2 s sT
  obtain ⟨a,fa,ax,_⟩ := ds_prefix_l I Z hw cols.real nw
  obtain ⟨u,uT,uw⟩ := (tree_branch_l I Z hw sync.words fw).mp wp n nw
  have fu := uw.isSetFunctionFromTo fw (hw.transitive kp n nw)
  have rt := (ds_restrict_iff_l I (fn0_function_l kp st.2.2) ft.1).mpr tt
  have rs := (ds_restrict_iff_l I fs cols.mark.1).mpr sh
  have read i b : Rd_entry_d i b s ↔ ∃ y l, Td_sync_at_d u i y b l := by
    constructor
    · intro ib
      obtain ⟨in₀,ib₀⟩ := (rs.2 i b).mp ib
      have iw := hw.transitive kp n nw i in₀
      obtain ⟨y,_,iy⟩ := cols.real.2.2 i iw
      obtain ⟨l,_,il⟩ := cols.number.2.2 i iw
      obtain ⟨p,q,ip,py,qb⟩ := (cols.rows i y b l).mpr ⟨iy,ib₀,il⟩
      exact ⟨y,l,p,q,(uw.2 i p).mpr ⟨in₀,ip⟩,py,qb⟩
    · rintro ⟨y,l,p,q,ip,py,qb⟩
      obtain ⟨in₀,ip₀⟩ := (uw.2 i p).mp ip
      exact (rs.2 i b).mpr ⟨in₀,((cols.rows i y b l).mp ⟨p,q,ip₀,py,qb⟩).2.1⟩
  obtain ⟨X,E,ws,eU,sec⟩ := prod.tag_section_l Z fiber old tags bp bij.1.1 law pull empty nw
    (fn0_of_function_l kp fu) uT (xt.restrict_l Z ax rt uw) st read sR kU
  exact ⟨E,U,X,a,nU,eU,fun z => (ws z).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩,
    fn0_of_function_l kp fa,(ds_restrict_iff_l I fa cols.real.1).mp ax,sec⟩

end YesMetaZFC.SetTheory.LargeCardinal
