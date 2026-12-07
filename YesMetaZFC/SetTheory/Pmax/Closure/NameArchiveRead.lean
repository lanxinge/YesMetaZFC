import YesMetaZFC.SetTheory.Pmax.Closure.NameDecisionPrepare
import YesMetaZFC.SetTheory.Pmax.Closure.NameMarkerCheck

/-! # 在实际泛型标记档案的末行读取同一原名称 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private theorem cl_name_range_move_l {ω c d X R Y S C C' T T' j : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (sx : Smem_d I c X R) (sy : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    (tt : Rd_entry_d T T' j) (cc : Rd_entry_d C C' j) (range : M.IsRangeOf I T C) :
    M.IsRangeOf I T' C' := by
  let φ : Formula 1 2 := .forallE (.iff (.mem .newest (.bound 1))
    (.existsE (rd_entry0_m .newest (.bound 1) (.bound 3))))
  have free : φ.FreeClosed := by
    have entry := rd_entry0_m_freeClosed (.newest : Term 4) (.bound 1) (.bound 3) rfl rfl rfl
    exact ⟨⟨rfl,rfl⟩,entry⟩
  -- 值域公式在传递源与目标中可由图的实际坐标读回。
  have read {B b V A F : M.Domain} (sb : Smem_d I b B V) (tr : M.TransitiveSet B)
      (aB : M.mem A B) (fB : M.mem F B) :
      let L := smdl_structure_l I (R := V) sb.1.2.1
      Formula.satisfies (⟨Fin.cases ⟨A,aB⟩ (fun _ => ⟨F,fB⟩),fun _ => ⟨F,fB⟩⟩ : Env L 2) φ ↔
        M.IsRangeOf I A F := by
    dsimp only
    let L := smdl_structure_l I (R := V) sb.1.2.1
    let α : L.Domain := ⟨A,aB⟩
    let f : L.Domain := ⟨F,fB⟩
    let ρ : Env L 2 := ⟨Fin.cases α (fun _ => f),fun _ => f⟩
    have entry (y x : L.Domain) : Formula.satisfies ((ρ.push y).push x)
        (rd_entry0_m .newest (.bound 1) (.bound 3)) ↔ Rd_entry_d x.val y.val F :=
      (smem_delta_image_l I sb tr (rd_entry0_delta_l ..) _).trans (rd_entry0_sat_l Z.1 ..)
    have mem := smem_member_l I sb.1 sb.2
    change Formula.satisfies ρ φ ↔ _
    simp only [schema_read, φ,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff,Formula.satisfies_exists_iff,entry]
    refine ⟨fun h y => ⟨fun yA => ?_,fun ⟨x,xy⟩ => ?_⟩,fun h y => ⟨fun yA => ?_,fun ⟨x,xy⟩ => ?_⟩⟩
    · let v : L.Domain := ⟨y,tr A aB y yA⟩
      obtain_dep ⟨x,xy⟩ := (h v).mp ((mem v α).mpr yA)
      exact ⟨x.val,xy⟩
    · have coords := rd_entry_transitive_l tr fB xy
      let v : L.Domain := ⟨y,coords.2⟩
      exact (mem v α).mp ((h v).mpr ⟨⟨x,coords.1⟩,xy⟩)
    · obtain_dep ⟨x,xy⟩ := (h y.val).mp ((mem y α).mp yA)
      exact ⟨⟨x,(rd_entry_transitive_l tr fB xy).1⟩,xy⟩
    · exact (mem y α).mpr ((h y.val).mpr ⟨x.val,xy⟩)
  let α := map.1.1.input_mem_of_pairMember tt
  let β := map.1.1.output_mem_of_pairMember tt
  let f := map.1.1.input_mem_of_pairMember cc
  let g := map.1.1.output_mem_of_pairMember cc
  exact (read sy ty β g).mp ((smap_source_l I Z hw sx.1 sy.1 map φ free
    ⟨Fin.cases ⟨T,α⟩ (fun _ => ⟨C,f⟩),fun _ => ⟨C,f⟩⟩
    ⟨Fin.cases ⟨T',β⟩ (fun _ => ⟨C',g⟩),fun _ => ⟨C',g⟩⟩
    (Fin.cases tt (fun _ => cc))).mp ((read sx tx α f).mpr range))

private theorem cl_name_complement_move_l {ω c d X R Y S κ κ' E E' F F' j : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (sx : Smem_d I c X R) (sy : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    (kk : Rd_entry_d κ κ' j) (ee : Rd_entry_d E E' j) (ff : Rd_entry_d F F' j)
    (compl : ∀ α, M.mem α F ↔ M.mem α κ ∧ ¬ M.mem α E) :
    ∀ α, M.mem α F' ↔ M.mem α κ' ∧ ¬ M.mem α E' := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ .conj (Formula.forallMem .newest (.conj (.mem .newest (.bound 2)) (.neg (.mem .newest (.bound 3)))))
      (Formula.forallMem (.bound 1) (.imp (.neg (.mem .newest (.bound 3))) (.mem .newest (.bound 1))))
    delta0 := deltaₛ .conj (.forallMem _ (.conj (.mem ..) (.neg (.mem ..)))) (.forallMem _ (.imp (.neg (.mem ..)) (.mem ..))) }
  let env (F κ E : M.Domain) : Env M 3 := ⟨Fin.cases F (Fin.cases κ (fun _ => E)),fun _ => F⟩
  have sat F κ E : Formula.satisfies (env F κ E) φ.code.erase ↔
      ∀ α, M.mem α F ↔ M.mem α κ ∧ ¬ M.mem α E := by
    simp only [schema_read, φ,Formula.satisfies_conj_iff,Formula.satisfies_forallMem_iff,
      Formula.satisfies_mem_iff,Formula.satisfies_neg_iff,Formula.satisfies_imp_iff]
    exact ⟨fun ⟨a,b⟩ x => ⟨a x,fun h => b x h.1 h.2⟩,
      fun h => ⟨fun x => (h x).mp,fun x xκ xe => (h x).mpr ⟨xκ,xe⟩⟩⟩
  exact (sat F' κ' E').mp ((smap_delta_l I Z hw tx ty sx sy map φ.code.erase φ.code.closed φ.delta0
    (env F κ E) (env F' κ' E') (Fin.cases ff (Fin.cases kk (fun _ => ee)))).mp ((sat F κ E).mpr compl))

/-- 对每个实际加强档案，像条件族的所有自环都在原加强图中。
    这是固定关系上的逐元素检验，可在地面模型表述。 -/
theorem Co_prepared_q_d.archive_name_qualify_l {ω Ω A z X p a x q s H B f g i R T T' : M.Domain}
    {v : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p a x v)
    (P : Co_pmax_condition_d Z ω Ω z q) (S : Co_pmax_condition_d Z ω Ω z s)
    (sameD : P.D = Q.D) (sameJ : P.J.val = Q.J.val)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω)
    (zero : ∀ x, ¬ M.mem x z) (zw : M.mem z ω) (iw : M.mem i ω)
    (hH : H_d I Ω H) (baire : Baire_d I ω B) (sub : M.MemberSubset A B) (index : Kc_index_d I ω f g)
    (codes : ∀ p r, Rd_entry_d p r R ↔ ∃ b, M.mem b A ∧ Co_name_label_d H ω z f g b p r i)
    (source : ∀ r, M.mem r T → Kh_counted_in_d Q.D ω r ∧ Rd_entry_d r r R)
    {t : Fin 19 → M.Domain} (archive : Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val s t)
    (tt : Rd_entry_d T T' (t 14)) :
    ∀ r, M.mem r T' → Rd_entry_d r r R := by
  let lim := co_hartogs_omega_limit_l K hw hΩ
  let wΩ := cl_omega_below_hartogs_l K hw hΩ
  have elem := Q.root_hc_l CM hw (hΩ.1.transitive ω wΩ z zw) zero
  obtain_dep ⟨wH,fH,gH⟩ := co_name_stage_index_l Z hw lim wΩ hH index elem
  have srcRead := co_name_stage_label_l Z hw lim wΩ hΩ hH baire sub zw index elem
  have srcBits r (rT : M.mem r T) : Kh_counted_in_d Q.D ω r ∧
      Co_name_stage_bit_d (Kh_counted_in_d Q.D ω) Q.A₀ ω z f g r r i := by
    obtain_dep ⟨cnt,rr⟩ := source r rT
    exact ⟨cnt,(srcRead r r i cnt cnt iw).mpr ((codes r r).mp rr)⟩
  obtain_dep ⟨tr,sm,map,_,A',aa,elem'⟩ := Q.archive_stage_hc_l CM P S sameD sameJ wf hw hΩ archive
  obtain_dep ⟨wH',fH',gH'⟩ := co_name_stage_index_l Z hw lim wΩ hH index elem'
  have moved := co_name_order_family_move_l Z hw Q.transitive tr Q.src sm map wH (wH.transitive_l zw) fH gH
    (wH.transitive_l iw) wH' (wH'.transitive_l zw) fH' gH' (wH'.transitive_l iw) tt aa
  intro r rT
  obtain_dep ⟨cnt,bit⟩ := moved.mp srcBits r rT
  exact (codes r r).mpr ((co_name_stage_label_l Z hw lim wΩ hΩ hH baire sub zw index elem'
    r r i cnt cnt iw).mp bit)

/-- 一个实际加强的保存档案把运行、值域以及两侧决定集送到同一个传递标记行。
    对该行高度以下的每一位，从像族中读出有内部计数证书的实际决定条件。 -/
theorem Co_prepared_q_d.archive_name_read_l {ω Ω A z X p a x q s H B f g o C T E F V U : M.Domain}
    {v : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p a x v)
    (P : Co_pmax_condition_d Z ω Ω z q) (S : Co_pmax_condition_d Z ω Ω z s)
    (sameD : P.D = Q.D) (sameJ : P.J.val = Q.J.val)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω)
    (zero : ∀ x, ¬ M.mem x z) (zw : M.mem z ω) (ow : M.mem o ω)
    (hH : H_d I Ω H) (baire : Baire_d I ω B) (sub : M.MemberSubset A B) (index : Kc_index_d I ω f g)
    (yes : ∀ p α, Rd_entry_d p α V ↔ ∃ b, M.mem b A ∧ Co_name_label_d H ω z f g b p α o)
    (no : ∀ p α, Rd_entry_d p α U ↔ ∃ b, M.mem b A ∧ Co_name_label_d H ω z f g b p α z)
    (cD : M.mem C Q.D) (tD : M.mem T Q.D) (eD : M.mem E Q.D) (fD : M.mem F Q.D)
    (range : M.IsRangeOf I T C)
    (pos : Co_name_chain_bits_d Q.D ω z f g o Q.A₀ C Q.k.val E)
    (neg : Co_name_chain_bits_d Q.D ω z f g z Q.A₀ C Q.k.val F)
    (compl : ∀ α, M.mem α F ↔ M.mem α Q.k.val ∧ ¬ M.mem α E)
    {t : Fin 19 → M.Domain} (archive : Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val s t) :
    M.TransitiveSet (t 12) ∧ Smem_d I (t 11) (t 12) (t 13) ∧
    ∃ T' E', Rd_entry_d T T' (t 14) ∧ Rd_entry_d E E' (t 14) ∧
      Cl_name_marker_bits0_d ω S.k.val (t 12) T' E' V U := by
  obtain_dep ⟨tr,sm,map,kk,A',aa,elem⟩ := Q.archive_stage_hc_l CM P S sameD sameJ wf hw hΩ archive
  let lim := co_hartogs_omega_limit_l K hw hΩ
  let wΩ := cl_omega_below_hartogs_l K hw hΩ
  have srcElem := Q.root_hc_l CM hw (hΩ.1.transitive ω wΩ z zw) zero
  obtain_dep ⟨wH,fH,gH⟩ := co_name_stage_index_l Z hw lim wΩ hH index srcElem
  obtain_dep ⟨wH',fH',gH'⟩ := co_name_stage_index_l Z hw lim wΩ hH index elem
  have zH := wH.transitive_l zw
  have zH' := wH'.transitive_l zw
  obtain_dep ⟨C',_,cc⟩ := map.1.1.2.2 C cD
  obtain_dep ⟨T',_,tt⟩ := map.1.1.2.2 T tD
  obtain_dep ⟨E',_,ee⟩ := map.1.1.2.2 E eD
  obtain_dep ⟨F',_,ff⟩ := map.1.1.2.2 F fD
  have range' := cl_name_range_move_l CM hw Q.transitive tr Q.src sm map tt cc range
  have pos' := (co_name_chain_bits_move_l Z hw Q.transitive tr Q.src sm map
    wH zH fH gH (wH.transitive_l ow) wH' zH' fH' gH' (wH'.transitive_l ow) aa cc kk ee).mp pos
  have neg' := (co_name_chain_bits_move_l Z hw Q.transitive tr Q.src sm map
    wH zH fH gH zH wH' zH' fH' gH' zH' aa cc kk ff).mp neg
  have diff := cl_name_complement_move_l CM hw Q.transitive tr Q.src sm map kk ee ff compl
  have label := co_name_stage_label_l Z hw lim wΩ hΩ hH baire sub zw index elem
  refine_pack ⟨tr,sm,T',E',tt,ee,cl_name_marker_bits0_iff_l.mpr ⟨wH'.mem_l tr,fun α aκ => ?_⟩⟩
  rcases Classical.em (M.mem α E') with aE | aE
  · obtain_dep ⟨_,β,_,_,p,bp,aH,pH,b⟩ := (pos' α).mp aE
    exact ⟨p,(range' p).mpr ⟨β,bp⟩,pH,fun _ => (yes p α).mpr ((label p α o pH aH ow).mp b),
      fun h => (h aE).elim⟩
  · obtain_dep ⟨_,β,_,_,p,bp,aH,pH,b⟩ := (neg' α).mp ((diff α).mpr ⟨aκ,aE⟩)
    exact ⟨p,(range' p).mpr ⟨β,bp⟩,pH,fun h => (aE h).elim,
      fun _ => (no p α).mpr ((label p α z pH aH zw).mp b)⟩

end YesMetaZFC.SetTheory.Pmax
