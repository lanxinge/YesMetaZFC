import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedSeedSection
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SourceProjection

/-! # 从有限种子派生真实超滤，并沿精确种子前缀投影 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

structure Td_seed_measure_d (l Y Y' D D' g a R U V : M.Domain) : Prop where
  words : M.IsFunctionSpace I D l Y
  image : Rd_entry_d D D' g
  image_words : ∀ x, M.mem x V → (M.mem x D' ↔ Fn0_d l Y' x)
  seed : M.mem a D'
  decisions : Ed_filter_d I g a D U
  ultra : FilterZF.Maximal_d (ℳ := M) D U
  concentrated : M.mem R U

/-- 共用支撑的每个定长词域及其完整幂集都在根秩层。原种子给出集中于
    实际下降纤维的超滤子。 -/
theorem Td_seed_section_d.measure_l
    {ω J μY s l Y H C K γ R η W V c d R₀ R₁ g Y' a R' : M.Domain}
    (sec : Td_seed_section_d Z μY J s l Y C K γ R)
    (letters : Td_seed_alphabet_d Z ω J γ W Y H)
    (hw : M.IsOmega ω) (lw : M.mem l ω) (rank : V_d I η W) (lim : M.IsLimitOrdinal η)
    (src : Smem_d I c W R₀) (dst : Smem_d I d V R₁) (tr : M.TransitiveSet V)
    (map : Smap_d I ω c d W V g) (wW : M.mem ω W) (YY' : Rd_entry_d Y Y' g)
    (aV : M.mem a V) (fn : Fn0_d l Y' a) (rR : Rd_entry_d R R' g) (aR : M.mem a R') :
    ∃ D D' U, M.mem D W ∧ Td_seed_measure_d Z l Y Y' D D' g a R U V := by
  let kp := ZF.modelsKP Z
  have tw := v_transitive_l I rank
  obtain_dep ⟨D,space⟩ := ZF.exists_functionSpace Z I l Y
  have dW := v_subset_mem_l I rank letters.words_mem (fun x hx => (letters.words x).mpr ⟨l,lw,(space x).mp hx⟩)
  obtain_dep ⟨P,power⟩ := ZF.exists_powerSet Z D
  have pW := v_power_mem_l I rank lim dW power
  obtain_dep ⟨D',_,DD'⟩ := map.1.1.2.2 D dW
  have ll := map.natural_l Z hw tw tr src dst wW l lw
  let φ : Formula 1 4 := .iff (.mem .newest (.bound 1)) (fn0_m (.bound 3) (.bound 2) .newest)
  let ρ : Env M 3 := ⟨Fin.cases D (Fin.cases Y (fun _ => l)),fun _ => D⟩
  let ξ : Env M 3 := ⟨Fin.cases D' (Fin.cases Y' (fun _ => l)),fun _ => D'⟩
  have transfer := map.forall_delta_l Z hw tw tr src dst φ
    (by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed])
    (.iff (.mem ..) (fn0_delta_l ..)) ρ ξ (Fin.cases DD' (Fin.cases YY' (fun _ => ll)))
  simp only [φ,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,fn0_sat_l Z.1] at transfer
  have words : ∀ x, M.mem x V → (M.mem x D' ↔ Fn0_d l Y' x) :=
    transfer.mp (fun x _ => (space x).trans ⟨fn0_of_function_l kp,fn0_function_l kp⟩)
  have ad := (words a aV).mpr fn
  obtain_dep ⟨o,empty⟩ := KP.exists_empty kp
  have emb : Spred_emb_d I ω W o V o g := ⟨c,R₀,d,R₁,src.empty_pred_l I empty,dst.empty_pred_l I empty,map⟩
  obtain_dep ⟨U,u,ultra⟩ := ed_ultrafilter_l I Z hw emb tw tr power pW DD' ad
  have small : M.MemberSubset R D := fun x hx => (space x).mpr (fn0_function_l kp ((sec.members x).mp hx).1)
  exact_pack ⟨D,D',U,dW,space,DD',words,ad,u,ultra,(ed_filter_member_l I map.1.1.1 u small rR).mpr aR⟩

/-- 派生测度的完备界来自同一根腿逐点固定的序数段。 -/
theorem Td_seed_measure_d.complete_l {ω l Y Y' D D' g a R U V η W c d R₀ R₁ κ : M.Domain}
    (measure : Td_seed_measure_d Z l Y Y' D D' g a R U V)
    (hw : M.IsOmega ω) (rank : V_d I η W) (lim : M.IsLimitOrdinal η)
    (src : Smem_d I c W R₀) (dst : Smem_d I d V R₁) (tr : M.TransitiveSet V)
    (map : Smap_d I ω c d W V g) (ord : M.IsOrdinal κ)
    (fixed : ∀ x, M.mem x κ → Rd_entry_d x x g) : Ed_complete_d κ D U := by
  obtain_dep ⟨b,empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  have emb : Spred_emb_d I ω W b V b g :=
    ⟨c,R₀,d,R₁,src.empty_pred_l I empty,dst.empty_pred_l I empty,map⟩
  exact ed_complete_fixed_l I Z hw emb tr rank lim ord fixed measure.image measure.seed measure.decisions

/-- 非空有限标记词给出集中于下降纤维的真实地面超滤。
    超滤与种子使用同一共用复制中的末标记嵌入。 -/
theorem Td_seed_table_d.marked_measure_l (CM : M.Models ZFC)
    {ω o c X C V A π z W α t L' D A' F θ e P τ χ η γ S A₀ J Y Y₀ s w h
      T Q G E Λ H Q' G' : M.Domain} {μ : Td_mark_context_m M}
    (seeds : Td_seed_table_d Z D e F θ S A₀ J μ) (letters : Td_seed_alphabet_d Z ω J γ W Y Y₀)
    (dsc : Td_bad_descents_d Z ω L' D A' F θ μ) (bad : Td_bad_marks_d Z ω L' D μ)
    (p : Td_mark_pool_d Z ω o c X C V μ) (work : Td_work_pool_d Z μ o X A π z W α t L')
    (empty : ∀ x, ¬ M.mem x o) (code : M.IsSetInjectionFromTo I e D P)
    (power : M.IsPowerSetOf P ω) (card : M.IsCardinalOf I τ P) (succ : M.IsHartogsNumber I χ τ)
    (closed₀ : Ec_closed_d τ W) (γη : M.mem γ η)
    (rank : V_d I η W) (lim : M.IsLimitOrdinal η) (wη : M.mem ω η)
    (bound : Td_root_bound_d Z ω o L' F γ X A π z W α μ)
    (tree : It_tree_d Z ω c ω T Q G E) (hist : Ic_history_d Z ω T Q G E Λ ω H T Q' G')
    (root : Ic_at_d H o X A π z W α) (cut : Td_mark_work_d L' h H Q' G' T Q G E)
    (fh : M.IsSetFunction I h)
    (sh : M.MemberSubset s h) (sw : Rd_entry_d s w J) :
    ∃ m l v q j X₁ A₁ π₁ z₁ W₁ α₁ g Y₁ a P₁ K R D₀ D₁ U,
      M.SuccessorOf l m ∧ Fn0_d l μ.Y s ∧ Rd_entry_d m v s ∧ KPair_d M v q j ∧
      Ic_at_d H j X₁ A₁ π₁ z₁ W₁ α₁ ∧ Rd_entry_d j z₁ Q' ∧
      It_map_d G' o j g ∧ Rd_entry_d Y Y₁ g ∧ M.mem a W₁ ∧ M.mem D₀ W ∧ M.mem R W ∧
      Td_seed_sequence_d μ.Y J h G' j l Y₁ a ∧ Td_seed_section_d Z μ.Y J s l Y P₁ K γ R ∧
      Td_seed_measure_d Z l Y Y₁ D₀ D₁ g a R U W₁ ∧ Ed_complete_d χ D₀ U := by
  let kp := ZF.modelsKP Z
  have hw := tree.omega
  have γW := ZF.v_ordinal_mem_l I Z rank γη
  obtain_dep ⟨m,l,v,q,j,X₁,A₁,π₁,z₁,W₁,α₁,g,Y₁,a,ms,fs,mv,vj,last,jz,hg,YY₁,aW,seq⟩ :=
    seeds.sequence_l Z CM letters bad p work empty code power card closed₀ γW bound tree hist root cut fh sh sw
  have mark : Td_mark_tree_d Z ω μ.F μ.L μ.Y μ.B μ.T := p.time ▸ p.tree
  have sT := ((seeds.domain s).mp (seeds.function.input_mem_of_pairMember sw)).1
  obtain_dep ⟨l',l'w,fs'⟩ := (mark.words s).mp (mark.tree.1 s sT)
  have fs₀ := fn0_function_l kp fs
  have lw := (fs₀.2.1.eq Z.1 fs'.2.1).symm ▸ l'w
  obtain_dep ⟨P₁,K,R,pc,pW,kW,rW,sec⟩ := seeds.section_l Z letters mark hw code power rank lim wη sT lw fs₀
  obtain_dep ⟨R',RR',aR⟩ := sec.concentrates_l Z CM seeds letters dsc bad p work empty code power card closed₀ γW
    bound tree hist root cut fh fs₀ sh lw last hg YY₁ aW seq pc pW kW rW
  obtain_dep ⟨_,_,oz,rr⟩ := hist.row_l Z root
  obtain_dep ⟨_,_,R₀,_,_,_,_,_,mW,_,work₀,_,_,_,_⟩ := rr
  obtain_dep ⟨_,_,_,rr₁⟩ := hist.row_l Z last
  obtain_dep ⟨_,_,R₁,_,_,_,_,_,m₁,_,work₁,_,_,_,_⟩ := rr₁
  have map := hist.diagram.elementary o j g z W R₀ z₁ W₁ R₁ hg oz jz mW.1 m₁.1
  obtain_dep ⟨D₀,D₁,U,dW,measure⟩ := sec.measure_l Z letters hw lw rank lim mW m₁ work₁.source.transitive map
    work₀.source.omega_mem YY₁ aW seq.function RR' aR
  have jw := (hist.diagram.model_domain j).mpr ⟨z₁,jz⟩
  have fixed := (hist.continuum_l Z CM tree empty root closed₀ power card j X₁ A₁ π₁ z₁ W₁ α₁ jw last).2 o g hg
  have fix x (xχ : M.mem x χ) :=
    fixed x (succ.1.mem xχ) ((succ.2 x (succ.1.mem xχ)).mp xχ)
  have complete := measure.complete_l Z hw rank lim mW m₁ work₁.source.transitive map succ.1 fix
  exact_pack ⟨m,l,v,q,j,X₁,A₁,π₁,z₁,W₁,α₁,g,Y₁,a,P₁,K,R,D₀,D₁,U,ms,fs,mv,vj,last,jz,hg,YY₁,aW,dW,rW,
    seq,sec,measure,complete⟩

/-- 投影律直接读取两个真实种子。地面子集按图限制取逆像，
    所有判断都沿实际三角形的三条嵌入。 -/
theorem Td_seed_measure_d.project_l
    {ω c d e X V₀ V₁ R S₀ S₁ g₀ g₁ g l l' Y Y₀ Y₁ D D' H H' a b a' T T' U U' A η : M.Domain}
    (hw : M.IsOmega ω) (rank : V_d I η X) (st : M.TransitiveSet V₁)
    (mx : Smem_d I c X R) (mt : Smem_d I e V₁ S₁)
    (endMap : Smap_d I ω c e X V₁ g₁) (edge : Smap_d I ω d e V₀ V₁ g)
    (triangle : ∀ x y z, Rd_entry_d x y g₀ → Rd_entry_d y z g → Rd_entry_d x z g₁)
    (first : Td_seed_measure_d Z l Y Y₀ D D' g₀ a T U V₀)
    (late : Td_seed_measure_d Z l' Y Y₁ H H' g₁ b T' U' V₁)
    (lY : Rd_entry_d Y Y₁ g₁) (lY₀ : Rd_entry_d Y Y₀ g₀)
    (wV : M.mem ω V₀) (lw : M.mem l ω) (sV : M.TransitiveSet V₀) (m₀ : Smem_d I d V₀ S₀)
    (aimg : Rd_entry_d a a' g) (restrict : M.IsRestrictionOf I a' b l)
    (dX : M.mem D X) (hX : M.mem H X) (aD : M.MemberSubset A D)
    (firstMap : Smap_d I ω c d X V₀ g₀) :
    ∃ B, (∀ x, M.mem x B ↔ M.mem x H ∧ ∃ r, M.mem r A ∧ M.MemberSubset r x) ∧
      (M.mem A U ↔ M.mem B U') := by
  let kp := ZF.modelsKP Z
  have sx := v_transitive_l I rank
  let τ : Env M 1 := ⟨fun _ => A,fun _ => A⟩
  let ψ : UnarySchema 1 := {code := closedₛ Formula.existsMem (.bound 1) (Formula.subset .newest (.bound 1))}
  obtain_dep ⟨B,sep⟩ := ZF.separation_exists_d Z ψ τ H
  have law x : M.mem x B ↔ M.mem x H ∧ ∃ r, M.mem r A ∧ M.MemberSubset r x := by
    apply (sep x).trans
    simp only [schema_read, ψ,Formula.satisfies_existsMem_iff,Formula.satisfies_subset_iff]
    rfl
  have bH : M.MemberSubset B H := fun x hx => ((law x).mp hx).1
  have fiber : ∀ x, M.mem x H → (M.mem x B ↔ ∃ r, M.mem r A ∧ M.MemberSubset r x) :=
    fun x hx => (law x).trans ⟨And.right,fun h => ⟨hx,h⟩⟩
  have AX := v_subset_mem_l I rank dX aD
  have BX := v_subset_mem_l I rank hX bH
  obtain_dep ⟨A₀,A₀V,AA₀⟩ := firstMap.1.1.2.2 A AX
  obtain_dep ⟨A₁,A₁V,A₀A₁⟩ := edge.1.1.2.2 A₀ A₀V
  have AA₁ := triangle A A₀ A₁ AA₀ A₀A₁
  obtain_dep ⟨B₁,_,BB₁⟩ := endMap.1.1.2.2 B BX
  obtain_dep ⟨Y₂,_,Y₀Y₂⟩ := edge.1.1.2.2 Y₀ (firstMap.1.1.output_mem_of_pairMember lY₀)
  have Y₂eq := endMap.1.1.1.2 Y Y₂ Y₁ (triangle Y Y₀ Y₂ lY₀ Y₀Y₂) lY
  have YY : Rd_entry_d Y₀ Y₁ g := Y₂eq ▸ Y₀Y₂
  have ff := (edge.function_l Z hw sV st m₀ mt (edge.natural_l Z hw sV st m₀ mt wV l lw)
    YY aimg).mp
      ((first.image_words a (sV D' (firstMap.1.1.output_mem_of_pairMember first.image) a first.seed)).mp first.seed)
  let φ : Formula 1 3 := Formula.forallMem (.bound 2) (.iff (.mem .newest (.bound 1))
    (Formula.existsMem (.bound 2) (Formula.subset .newest (.bound 1))))
  let ρ : Env M 3 := ⟨Fin.cases B (Fin.cases A (fun _ => H)),fun _ => H⟩
  let ξ : Env M 3 := ⟨Fin.cases B₁ (Fin.cases A₁ (fun _ => H')),fun _ => H'⟩
  have same := smap_delta_l I Z hw sx st mx mt endMap φ
    (by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed])
    (.forallMem _ (.iff (.mem ..) (.existsMem _ (.atom ..)))) ρ ξ
    (Fin.cases BB₁ (Fin.cases AA₁ (fun _ => late.image)))
  simp only [φ,Formula.satisfies_forallMem_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_existsMem_iff,Formula.satisfies_subset_iff] at same
  have bs := same.mp fiber b late.seed
  have comp : M.mem a' A₁ ↔ M.mem b B₁ := by
    refine ⟨fun ha => bs.mpr ⟨a',ha,(ds_restrict_iff_l I (fn0_function_l kp ff)
      (fn0_function_l kp ((late.image_words b (st H' (endMap.1.1.output_mem_of_pairMember late.image) b late.seed)).mp late.seed)).1).mp restrict⟩,?_⟩
    intro hb
    obtain_dep ⟨r,ra,rb⟩ := bs.mp hb
    have rV := st A₁ A₁V r ra
    obtain_dep ⟨D₁,_,D'D₁⟩ := edge.1.1.2.2 D' (firstMap.1.1.output_mem_of_pairMember first.image)
    have DD₁ := triangle D D' D₁ first.image D'D₁
    have prop : ∀ r, M.mem r V₁ → (M.mem r D₁ ↔ Fn0_d l Y₁ r) := by
      let ψ : Formula 1 4 := .iff (.mem .newest (.bound 1)) (fn0_m (.bound 3) (.bound 2) .newest)
      let η : Env M 3 := ⟨Fin.cases D' (Fin.cases Y₀ (fun _ => l)),fun _ => D'⟩
      let ζ : Env M 3 := ⟨Fin.cases D₁ (Fin.cases Y₁ (fun _ => l)),fun _ => D₁⟩
      have ll := edge.natural_l Z hw sV st m₀ mt wV l lw
      have tr := edge.forall_delta_l Z hw sV st m₀ mt ψ
        (by simp -implicitDefEqProofs [ψ,Definitional.Formula.FreeClosed])
        (.iff (.mem ..) (fn0_delta_l ..)) η ζ (Fin.cases D'D₁ (Fin.cases YY (fun _ => ll)))
      simp only [schema_read, ψ,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,fn0_sat_l Z.1] at tr
      exact tr.mp first.image_words
    have rD := ((endMap.subset_l Z hw sx st mx mt AA₁ DD₁).mp aD) r ra
    have fr := fn0_function_l kp ((prop r rV).mp rD)
    have fb := fn0_function_l kp ((late.image_words b (st H' (endMap.1.1.output_mem_of_pairMember late.image) b late.seed)).mp late.seed)
    have eq := ((ds_restrict_iff_l I fr fb.1).mpr rb).eq Z.1 restrict
    exact eq ▸ ra
  have old := ed_filter_member_l I firstMap.1.1.1 first.decisions aD AA₀
  have mid := Smap_d.member_l I Z hw m₀ mt edge aimg A₀A₁
  have new := ed_filter_member_l I endMap.1.1.1 late.decisions bH BB₁
  exact ⟨B,law,old.trans (mid.trans (comp.trans new.symm))⟩

end YesMetaZFC.SetTheory.LargeCardinal
