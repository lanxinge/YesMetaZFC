import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedFiberProjection
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedTagThread

section _merged_0_MarkedTagSections
/-! # 正负纤维积的有限截面及标签测度的集中性 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem td_zip_associated_l {n P f x t w a b v q : M.Domain}
    (law : ∀ p q, Rd_entry_d p q f ↔ M.mem p P ∧ ∃ x t a l r,
      KPair_d M l x t ∧ KPair_d M p l a ∧ KPair_d M r t a ∧ KPair_d M q x r)
    (fb : Fn0_d n P b) (wx : Td_zip_d x t w) (bw : Td_zip_d w a b)
    (vt : Td_zip_d t a v) (bq : Fseq_recode_d I f b q) : Td_zip_d x v q := by
  intro i z
  constructor
  · intro iz
    obtain_dep ⟨p,ip,pz⟩ := (bq.2 i z).mp iz
    obtain_dep ⟨_,x,t,a,l,r,xt,la,ta,xr⟩ := (law p z).mp pz
    obtain_dep ⟨l',a',il',ia',la'⟩ := (bw i p).mp ip
    obtain_dep ⟨el,ea⟩ := kpair_injective_l M la' la
    subst l' a'
    obtain_dep ⟨x',t',ix,it,xt'⟩ := (wx i l).mp il'
    obtain_dep ⟨ex,et⟩ := kpair_injective_l M xt' xt
    subst x' t'
    exact ⟨x,r,ix,(vt i r).mpr ⟨t,a,it,ia',ta⟩,xr⟩
  · rintro ⟨x,r,ix,ir,xr⟩
    obtain_dep ⟨t,a,it,ia,ta⟩ := (vt i r).mp ir
    obtain_dep ⟨l,xt⟩ := (I).total x t
    have il := (wx i l).mpr ⟨x,t,ix,it,xt⟩
    obtain_dep ⟨p,la⟩ := (I).total l a
    have ip := (bw i p).mpr ⟨l,a,il,ia,la⟩
    exact (bq.2 i z).mpr ⟨p,ip,(law p z).mpr ⟨(fb.bound_l ip).2,x,t,a,l,r,xt,la,ta,xr⟩⟩

set_predicate Td_tag_section_d / td_tag_section_m (n Q X D x E) in M :=
  ⟪∀ v, v ∈ E ↔ v ∈ X ∧ ∃ q ∈ D, Fn0_d(n,Q,q) ∧ Td_zip_d(x,v,q)⟫

/-- 合法同步词的重括号截面含有该标记和标签所选的实际测度一集。 -/
theorem Td_fiber_product_d.tag_section_l
    {ω χ o L A B V P Q H J γ T F₀ Gₘ U₀ Uₚ S L' C G P_f F_f T_f W D g K G_t U_t n w x t s k U R : M.Domain}
    (product : Td_fiber_product_d Z ω o L V B H F₀ T G Gₘ U₀ P_f F_f T_f)
    (fiber : Td_fiber_table_d Z o L J B H γ W Gₘ U₀ C G)
    (old : Td_measure_pool_d Z ω χ o L' L J B γ S Gₘ U₀ Uₚ)
    (tags : Td_tag_measure_pool_d Z ω o L A B P W Gₘ U₀ K G_t U_t)
    (pair : M.IsCartesianProduct I P_f V B)
    (map : M.IsSetFunctionFromTo I g P_f Q)
    (law : ∀ p q, Rd_entry_d p q g ↔ M.mem p P_f ∧ ∃ x t a l r,
      KPair_d M l x t ∧ KPair_d M p l a ∧ KPair_d M r t a ∧ KPair_d M q x r)
    (pull : Tr_pull_d I g F_f D T_f)
    (empty : ∀ y, ¬ M.mem y o) (nw : M.mem n ω) (fw : Fn0_d n V w) (wt : M.mem w T)
    (xt : Td_zip_d x t w) (idx : Td_tag_index_d n L A k s t)
    (read : ∀ i u, Rd_entry_d i u s ↔ ∃ a j, Td_sync_at_d w i a u j)
    (sR : Rd_entry_d s R G) (kU : Rd_entry_d k U G_t) :
    ∃ X E, M.IsFunctionSpace I X n P ∧ M.mem E U ∧ Td_tag_section_d n Q X D x E := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨n',s',t',Y,X,U',f,ix,yspace,xspace,src,tag,push,ultra,_,_,_⟩ := (tags.row k U kU).measure_l Z old
  obtain_dep ⟨es,et⟩ := kpair_injective_l M ix.1 idx.1
  subst s' t'
  have e := (fn0_function_l kp ix.2.1).2.1.eq Z.1 (fn0_function_l kp idx.2.1).2.1
  subst n'
  obtain_dep ⟨m,C₀,K₀,fs,sec,hit⟩ := fiber.section_at s R sR
  have e := (fn0_function_l kp fs).2.1.eq Z.1 (fn0_function_l kp idx.2.1).2.1
  subst m
  have zero (e : n = o) : M.mem R U' := by
    subst n
    have whole := Z.1.eq_of_same_members R Y fun a => by
      rw [sec.members a,yspace a]
      refine ⟨fun h => fn0_function_l kp h.1,fun h => ⟨fn0_of_function_l kp h,?_,?_⟩⟩
      · intro i hi
        exact (empty i hi).elim
      · intro i hi
        exact (empty i hi).elim
    exact whole.symm ▸ ultra.1.2.1
  have rU : M.mem R U' := by
    rcases hit with ⟨e,r₀⟩ | ⟨V,sv,rv⟩
    · exact zero e
    · rcases src with ⟨e,_⟩ | su
      · exact zero e
      · exact (old.function.1.2 s V U' sv su) ▸ rv
  let ρ : Env M 4 := ⟨fun i => [x,D,n,Q].get i,fun _ => x⟩
  let φ : UnarySchema 4 := {code := closedₛ (Formula.existsMem (.bound 2)
    (.conj (fn0_m (.bound 4) (.bound 5) .newest) (td_zip_m (.bound 2) (.bound 1) .newest)))}
  obtain_dep ⟨E,sep⟩ := ZF.separation_exists_d Z φ ρ X
  have value : Td_tag_section_d n Q X D x E := by
    intro v
    apply (sep v).trans
    simp only [schema_read, φ,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,fn0_sat_l Z.1,td_zip_sat_l Z.1]
    rfl
  obtain_dep ⟨R',inverse⟩ := ed_pull_l Z Y f E
  have sub : M.MemberSubset R R' := by
    intro a aR
    have fa := ((sec.members a).mp aR).1
    have aY := (yspace a).mpr (fn0_function_l kp fa)
    obtain_dep ⟨v,vX,av⟩ := tag.2.2.1 a aY
    obtain_dep ⟨_,fv,vt⟩ := (tag.1 a v).mp av
    obtain_dep ⟨b,fb,bw⟩ := td_zip_exists_l Z pair fw fa
    have bT := (product.fiber n b w a s R nw fb fw fa bw wt idx.2.1 read sR).mpr aR
    obtain_dep ⟨q,fq,bq⟩ := ZF.fseq_compose_l I Z map (fn0_function_l kp fb)
    obtain_dep ⟨_,q',q'D,bq'⟩ := (pull b).mp bT
    have qD := bq'.unique_l I Z.1 bq ▸ q'D
    exact (inverse a).mpr ⟨aY,v,(value v).mpr ⟨vX,q,qD,fn0_of_function_l kp fq,td_zip_associated_l Z law fb xt bw vt bq⟩,av⟩
  exact ⟨X,E,xspace,(push.member_l Z.1 (fun v h => ((value v).mp h).1) inverse).mpr
    (ultra.1.2.2.1 R R' rU sub (fun a h => ((inverse a).mp h).1)),value⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_0_MarkedTagSections

section _merged_1_MarkedRepresentation
/-! # 通常实数投影与可数完备测度塔的双向识别 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Td_section_test_d / td_section_test_m (ω P Q D x N n E) in M :=
  ⟪∃ U X s, rd_entry0_sat_l(n,U,N) ∧ E ∈ U ∧
    (∀ v, v ∈ X ↔ Fn0_d(n,P,v)) ∧ Fn0_d(n,ω,s) ∧ s ⊆ x ∧ Td_tag_section_d(n,Q,X,D,s,E)⟫

/-- 整塔来自一个固定池，且所有维数的实际截面均为测度一。 -/
noncomputable def Td_measured_projection_d (ω P Q D U_t x : M.Domain) : Prop :=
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
  obtain_dep ⟨N,_,sections,_,complete⟩ := h
  let ρ : Env M 6 := ⟨fun i => [N,x,D,Q,P,ω].get i,fun _ => x⟩
  let φ : BinarySchema 6 := {code := closedₛ (td_section_test_m (.bound 7) (.bound 6) (.bound 5)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have sat n E : φ.denote ρ n E ↔ Td_section_test_d ω P Q D x N n E := readₛ td_section_test_sat_l Z.1 ..
  obtain_dep ⟨C,E,fn,read⟩ := ZFC.collect_choice_l I CM φ ρ ω (fun n nw => by
    obtain_dep ⟨R,hR⟩ := sections n nw
    exact ⟨R,(sat n R).mpr hR⟩)
  have hit n R (nR : Rd_entry_d n R E) := (sat n R).mp (read n R nR)
  obtain_dep ⟨b,fb,thread⟩ := complete C E (fn0_of_function_l kp fn) (fun n R nR => by
    obtain_dep ⟨U,_,_,nU,rU,_⟩ := hit n R nR
    exact ⟨U,nU,rU⟩)
  obtain_dep ⟨q,fq,zip⟩ := td_zip_exists_l Z pair fx fb
  have qf := fn0_function_l kp fq
  refine ⟨q,qf,(tree_branch_l I Z hw words qf).mpr ?_,⟨fn0_function_l kp fx,fun i u => ?_⟩⟩
  · intro n nw
    obtain_dep ⟨R,_,nR⟩ := fn.2.2 n nw
    obtain_dep ⟨U,X,s,_,_,_,fs,sx,sec⟩ := hit n R nR
    obtain_dep ⟨v,vR,fv,vb⟩ := thread n R nR
    obtain_dep ⟨_,r,rD,fr,sr⟩ := (sec v).mp vR
    have sub := (Td_zip_d.subset_l Z fs fv fr sr zip).mpr ⟨sx,vb⟩
    exact ⟨r,rD,(ds_restrict_iff_l I (fn0_function_l kp fr) qf.1).mpr sub⟩
  · constructor
    · intro iu
      obtain_dep ⟨v,_,iv⟩ := fb.2.1 i (fx.bound_l iu).1
      obtain_dep ⟨p,c⟩ := (I).total u v
      exact ⟨p,v,(zip i p).mpr ⟨u,v,iu,iv,c⟩,c⟩
    · rintro ⟨p,v,ip,c⟩
      obtain_dep ⟨u',v',iu',iv',c'⟩ := (zip i p).mp ip
      exact (kpair_injective_l M c' c).1 ▸ iu'

private theorem td_tag_columns_l
    {ω A V T F w x h k : M.Domain} {μ : Td_mark_context_m M} {p : Td_sync_tables_m M}
    (sync : Td_sync_tree_d Z ω μ p A V F T) (fw : M.IsSetFunctionFromTo I w ω V)
    (cols : Td_sync_columns_d Z ω μ.Y w x h k) :
    ∃ t, M.IsSetFunctionFromTo I t ω A ∧ Td_zip_d x t w := by
  obtain_dep ⟨d,e,fd,fe,law⟩ := cl_pair_maps_l Z sync.alphabet
  obtain_dep ⟨y,fy,wy⟩ := ZF.fseq_compose_l I Z fd fw
  obtain_dep ⟨t,ft,wt⟩ := ZF.fseq_compose_l I Z fe fw
  have zip := td_zip_of_recode_l Z sync.alphabet fd fe law fw wy wt
  have into {i a} (ia : Rd_entry_d i a y) : Rd_entry_d i a x := by
    obtain_dep ⟨b,_,ib⟩ := ft.2.2 i (fy.input_mem_of_pairMember ia)
    obtain_dep ⟨c,ab⟩ := (I).total a b
    have ic := (zip i c).mpr ⟨a,b,ia,ib,ab⟩
    obtain_dep ⟨a',_,b',hb,ab'⟩ := (sync.alphabet c).mp (fw.output_mem_of_pairMember ic)
    have bA := (kpair_injective_l M ab' ab).2 ▸ hb
    obtain_dep ⟨u,_,v,_,uv⟩ := (sync.aux b).mp bA
    exact ((cols.rows i a u v).mp ⟨c,b,ic,ab,uv⟩).1
  have same := fy.1.1.eq_of_pairMember_iff Z.1 cols.real.1.1 (fun i a => ⟨into,fun ia => by
    obtain_dep ⟨b,_,ib⟩ := fy.2.2 i (cols.real.input_mem_of_pairMember ia)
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
  obtain_dep ⟨w,h,k,fw,wp,cols,complete⟩ :=
    (prod.projection_l Z sync hw bp space words bij assoc pull).mp hx
  obtain_dep ⟨t,ft,xt⟩ := td_tag_columns_l Z sync fw cols
  have hm := cols.mark_branch_l Z mark hw ((sync.branch_iff_l Z hw fw).mp wp)
  obtain_dep ⟨N,fn,rows,coherent,threads⟩ := tags.tower_l Z CM old empty hw mark.words raw tp cols.mark hm
    (fn0_of_function_l kp ft) complete
  refine ⟨N,fn,?_,coherent,threads⟩
  intro n nw
  obtain_dep ⟨U,_,nU⟩ := fn.2.1 n nw
  obtain_dep ⟨_,v,s,t₀,st,sh,tt,kU⟩ := (rows n U).mp nU
  have fs := fn0_function_l kp st.2.1
  have sT := hm s ((mark.words s).mpr ⟨n,nw,fs⟩) sh
  obtain_dep ⟨R,_,sR⟩ := fiber.function.2.2 s sT
  obtain_dep ⟨a,fa,ax,_⟩ := ds_prefix_l I Z hw cols.real nw
  obtain_dep ⟨u,uT,uw⟩ := (tree_branch_l I Z hw sync.words fw).mp wp n nw
  have fu := uw.isSetFunctionFromTo fw (hw.transitive kp n nw)
  have rt := (ds_restrict_iff_l I (fn0_function_l kp st.2.2) ft.1).mpr tt
  have rs := (ds_restrict_iff_l I fs cols.mark.1).mpr sh
  have read i b : Rd_entry_d i b s ↔ ∃ y l, Td_sync_at_d u i y b l := by
    constructor
    · intro ib
      obtain ⟨in₀,ib₀⟩ := (rs.2 i b).mp ib
      have iw := hw.transitive kp n nw i in₀
      obtain_dep ⟨y,_,iy⟩ := cols.real.2.2 i iw
      obtain_dep ⟨l,_,il⟩ := cols.number.2.2 i iw
      obtain_dep ⟨p,q,ip,py,qb⟩ := (cols.rows i y b l).mpr ⟨iy,ib₀,il⟩
      exact_pack ⟨y,l,p,q,(uw.2 i p).mpr ⟨in₀,ip⟩,py,qb⟩
    · rintro ⟨y,l,p,q,ip,py,qb⟩
      obtain ⟨in₀,ip₀⟩ := (uw.2 i p).mp ip
      exact (rs.2 i b).mpr ⟨in₀,((cols.rows i y b l).mp ⟨p,q,ip₀,py,qb⟩).2.1⟩
  obtain_dep ⟨X,E,ws,eU,sec⟩ := prod.tag_section_l Z fiber old tags bp bij.1.1 law pull empty nw
    (fn0_of_function_l kp fu) uT (xt.restrict_l Z ax rt uw) st read sR kU
  exact_pack ⟨E,U,X,a,nU,eU,fun z => (ws z).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩,
    fn0_of_function_l kp fa,(ds_restrict_iff_l I fa cols.real.1).mp ax,sec⟩

end YesMetaZFC.SetTheory.LargeCardinal
end _merged_1_MarkedRepresentation
