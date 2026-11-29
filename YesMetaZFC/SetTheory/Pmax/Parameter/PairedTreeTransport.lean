import YesMetaZFC.SetTheory.Pmax.Parameter.PairedTreeCertificate
import YesMetaZFC.SetTheory.HereditaryPairBound
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.TreeProjectionEmbedding
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! # 同步树排斥秩在实际坍塌与初等图中的运输 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel Descriptive LargeCardinal
universe u
variable {M : Structure.{u}}

variable (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

/-- 同步节点是两树的积的子集。秩满到其序数界，所以只需原极限基数的遗传大小预算。 -/
theorem ka_rank_hmem_l {ω θ K P Q F G T U Γ : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (card : M.IsCardinal I θ)
    (hK : H_d I θ K) (tK : M.mem T K) (uK : M.mem U K)
    (pair : M.IsCartesianProduct I P ω Γ) (space : Fseq_space_d I ω P F) (space' : Fseq_space_d I ω Q G)
    (tree : Tree_d F T) (tree' : Tree_d G U)
    (no : ∀ x, Tp_projection_d I ω ω P F T x → ¬ Tp_projection_d I ω ω Q G U x) :
    ∃ D α H, M.mem D K ∧ M.mem α K ∧ M.mem H K ∧ Ka_rank_d ω P Q T U D α H := by
  obtain ⟨D,α,H,nodes,oα,fn,onto,drop⟩ := ka_paired_rank_l Z hw dc pair space space' tree tree' no
  obtain ⟨X,prod⟩ := ZF.exists_cartesianProduct Z I T U
  have small := ZF.h_product_limit_l Z hw lim wθ hK tK uK prod
  have dK := ZF.h_subsets_l I Z lim hK small D fun p pd => by
    obtain ⟨s,st,t,tu,_,_,pq,_⟩ := (nodes p).mp pd
    exact (prod p).mpr ⟨s,st,t,tu,pq⟩
  obtain ⟨μ,μθ,dμ⟩ := ZF.hmem_size_l I Z ((hK D).mp dK)
  obtain ⟨g,gg⟩ := ZF.ordinal_image_bound_l I Z (lim.1.mem μθ) dμ fn onto
  have aθ : M.mem α θ := by
    rcases oα.trichotomy Z.1 lim.1 (KP.difference_exists_d kp) (KP.intersection_exists_d kp α θ) with eq | lt | gt
    · exact (ZF.cardinal_not_le_member_l I Z card μθ ⟨g,Z.1.eq_of_same_members α θ eq ▸ gg⟩).elim
    · exact lt
    · obtain ⟨f,ff⟩ := ZF.exists_inclusionInjection Z I (oα.transitive.memberSubset gt)
      exact (ZF.cardinal_not_le_member_l I Z card μθ (ZF.exists_compositionInjection Z I ff gg)).elim
  have aK := ZF.h_ordinal_l I Z lim hK aθ
  obtain ⟨Y,pro⟩ := ZF.exists_cartesianProduct Z I D α
  have hH := ZF.h_subsets_l I Z lim hK (ZF.h_product_limit_l Z hw lim wθ hK dK aK pro) H fun p ph => by
    obtain ⟨a,b,pair⟩ := fn.1.1 p ph
    exact (pro p).mpr ⟨a,fn.input_mem_of_pairMember ⟨p,pair,ph⟩,b,fn.output_mem_of_pairMember ⟨p,pair,ph⟩,pair⟩
  refine ⟨D,α,H,dK,aK,hH,oα,fn0_of_function_l kp fn,?_,fun p _ q _ a _ b _ => drop p q a b⟩
  intro s st t tu n nw sync
  obtain ⟨p,pt⟩ := (I).total s t
  exact ⟨p,(nodes p).mpr ⟨s,st,t,tu,n,nw,pt,sync⟩,pt⟩

/-- 对实际初等图，若完整目标行已传递，秩证书覆盖其中全部同步前缀。 -/
theorem ka_rank_move_l {ω X c R Y d S j P Q T U D α H P' Q' T' U' D' α' H' : M.Domain}
    (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    (ww : Rd_entry_d ω ω j) (pp : Rd_entry_d P P' j) (qq : Rd_entry_d Q Q' j)
    (tt : Rd_entry_d T T' j) (uu : Rd_entry_d U U' j) (dd : Rd_entry_d D D' j)
    (aa : Rd_entry_d α α' j) (hh : Rd_entry_d H H' j) :
    Ka_rank_d ω P Q T U D α H ↔ Ka_rank_d ω P' Q' T' U' D' α' H' := by
  let ρ : Env M 8 := ⟨fun i => [ω,P,Q,T,U,D,α,H].get i,fun _ => ω⟩
  let σ : Env M 8 := ⟨fun i => [ω,P',Q',T',U',D',α',H'].get i,fun _ => ω⟩
  let φ := ka_rank_m (.bound (0 : Fin 8)) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
  have move := smap_delta_l I Z hw trX trY src dst map φ
    (ka_rank_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl) (ka_rank_delta_l ..) ρ σ
    (Fin.cases ww (Fin.cases pp (Fin.cases qq (Fin.cases tt (Fin.cases uu (Fin.cases dd (Fin.cases aa
      (Fin.cases hh (fun i => Fin.elim0 i)))))))))
  exact (ka_rank_sat_l kp ρ ..).symm.trans (move.trans (ka_rank_sat_l kp σ ..))

/-- 从 Hθ 中的实际秩证书反射存在。共用时钟与两个树的逆像取自同一个坍塌图。 -/
theorem ka_rank_collapse_l {ω θ N c R K d S j P Q T U P' Q' T' U' D α H : M.Domain}
    (hw : M.IsOmega ω) (hK : H_d I θ K) (trN : M.TransitiveSet N)
    (src : Smem_d I c N R) (dst : Smem_d I d K S) (map : Smap_d I ω c d N K j)
    (ww : Rd_entry_d ω ω j) (pp : Rd_entry_d P P' j) (qq : Rd_entry_d Q Q' j)
    (tt : Rd_entry_d T T' j) (uu : Rd_entry_d U U' j)
    (dK : M.mem D K) (aK : M.mem α K) (hH : M.mem H K) (rank : Ka_rank_d ω P' Q' T' U' D α H) :
    ∃ E β J, M.mem E N ∧ M.mem β N ∧ M.mem J N ∧ Ka_rank_d ω P Q T U E β J := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let W := smdl_structure_l I (R := S) dst.1.2.1
  let f := map.1.1
  let ρ : Env L 5 := ⟨fun i => [⟨ω,f.input_mem_of_pairMember ww⟩,⟨P,f.input_mem_of_pairMember pp⟩,
    ⟨Q,f.input_mem_of_pairMember qq⟩,⟨T,f.input_mem_of_pairMember tt⟩,⟨U,f.input_mem_of_pairMember uu⟩].get i,
    fun _ => ⟨ω,f.input_mem_of_pairMember ww⟩⟩
  let σ : Env W 5 := ⟨fun i => [⟨ω,f.output_mem_of_pairMember ww⟩,⟨P',f.output_mem_of_pairMember pp⟩,
    ⟨Q',f.output_mem_of_pairMember qq⟩,⟨T',f.output_mem_of_pairMember tt⟩,⟨U',f.output_mem_of_pairMember uu⟩].get i,
    fun _ => ⟨ω,f.output_mem_of_pairMember ww⟩⟩
  let φ := ka_rank_m (.bound (3 : Fin 8)) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 2) (.bound 1) .newest
  have closed : φ.FreeClosed := ka_rank_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
  have delta : φ.IsDelta0 := ka_rank_delta_l ..
  have witness : Formula.satisfies (((σ.push ⟨D,dK⟩).push ⟨α,aK⟩).push ⟨H,hH⟩) φ := by
    apply (smem_delta_image_l I dst (ZF.h_transitive_l I Z hK) delta _).mpr
    exact (ka_rank_sat_l kp _ ..).mpr rank
  have move := smap_source_l I Z hw src.1 dst.1 map (.existsE (.existsE (.existsE φ))) closed ρ σ
    (Fin.cases ww (Fin.cases pp (Fin.cases qq (Fin.cases tt (Fin.cases uu (fun i => Fin.elim0 i))))))
  have exists₀ := move.mpr ((Formula.satisfies_exists_iff ..).mpr ⟨⟨D,dK⟩,
    (Formula.satisfies_exists_iff ..).mpr ⟨⟨α,aK⟩,(Formula.satisfies_exists_iff ..).mpr ⟨⟨H,hH⟩,witness⟩⟩⟩)
  simp only [Formula.satisfies_exists_iff] at exists₀
  obtain ⟨E,b,J,h⟩ := exists₀
  exact ⟨E.val,b.val,J.val,E.property,b.property,J.property,
    (ka_rank_sat_l kp _ ..).mp ((smem_delta_image_l I src trN delta _).mp h)⟩

end YesMetaZFC.SetTheory.Pmax
