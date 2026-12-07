import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryTail
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationOrdinalHistory
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationDescentCheck
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationLimit
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.Model.SetTheory.Embedding.Range
import YesMetaZFC.Model.SetTheory.Relations.Collapse

section _merged_0_RelationHistoryTailInput
/-! # 尾段的原后继滤子与极限满覆盖 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 尾段使用原后继滤子。原极限代表若出自尾段起点之前，先沿原箭头送到
    尾段起点，再用交换律读回同一个极限值。 -/
theorem il_tail_input_l {ω α T Q G z k κ₀ J₀ κ J H f β F Q' G' : M.Domain}
    (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T) (hz : ∀ x, ¬ M.mem x z)
    (tail : Il_tail_index_d α k z β F)
    (root : It_map_d G z k f) (kκ : Rd_entry_d κ₀ κ f) (kJ : Rd_entry_d J₀ J f)
    (steps : Il_input_successors_d Z ω α Q G z κ₀ J₀ H) (lim : Il_input_limits_d Z α Q G)
    (rows : ∀ u i c, Rd_entry_d u i F → (Rd_entry_d u c Q' ↔ Rd_entry_d i c Q))
    (maps : ∀ u v i j l, Rd_entry_d u i F → Rd_entry_d v j F → (It_map_d G' u v l ↔ It_map_d G i j l)) :
    ∃ H', Il_input_successors_d Z ω β Q' G' z κ J H' ∧ Il_input_limits_d Z β Q' G' ∧
      ∀ u x, Rd_entry_d u x H' ↔ ∃ i, Rd_entry_d u i F ∧ Rd_entry_d i x H := by
  obtain_dep ⟨H',fn,read⟩ := il_tail_pull_l Z tail.graph steps.1
  refine ⟨H',⟨fn,?_⟩,?_,read⟩
  · intro v u hv succ
    have hu := tail.ordinal.transitive v hv u succ.predecessor_mem
    obtain_dep ⟨i,iα,ui⟩ := tail.graph.2.1 u hu
    obtain_dep ⟨j,jα,vj⟩ := tail.graph.2.1 v hv
    have pred := tail.successor u v i j ui vj succ
    obtain_dep ⟨g,jg,verified⟩ := steps.2 j i jα pred
    obtain_dep ⟨p,zp⟩ := diag.map_l Z (diag.order.root_l Z hz i iα)
    refine ⟨g,(read v g).mpr ⟨j,vj,jg⟩,?_⟩
    intro q r K c X R b Y S l zq kr JK uc src vb dst uv
    have ki := (maps z u k i q tail.root ui).mp zq
    exact verified p r K c X R b Y S l zp
      (diag.comp z k i f q p root ki zp κ₀ κ r kκ kr)
      (diag.comp z k i f q p root ki zp J₀ J K kJ JK)
      ((rows u i c ui).mp uc) src ((rows v j b vj).mp vb) dst ((maps u v i j l ui vj).mp uv)
  · intro v b Y S hv limit vb dst y hy
    obtain_dep ⟨j,jα,vj⟩ := tail.graph.2.1 v hv
    have jl := tail.limit v j vj limit
    have jb := (rows v j b vj).mp vb
    obtain_dep ⟨i,ij,l,x,edge,xy⟩ := lim j b Y S jα jl jb dst y hy
    have kα := (tail.graph.bound_l tail.root).2
    have iα := diag.order.ordinal.transitive j jα i ij
    have after (lower : k = i ∨ M.mem k i) :
        ∃ u, M.mem u v ∧ ∃ l x, It_map_d G' u v l ∧ Rd_entry_d x y l := by
      obtain_dep ⟨u,_,ui⟩ := tail.cover i iα lower
      exact_pack ⟨u,(tail.order u v i j ui vj).mpr ij,l,x,(maps u v i j l ui vj).mpr edge,xy⟩
    rcases diag.order.ordinal.wellOrder.linear.compare i iα k kα with eq | ik | ki
    · exact after (.inl (Z.1.eq_of_same_members i k eq).symm)
    · have kj : M.mem k j := by
        have zv := limit.1.empty_mem_of_nonempty (ZF.modelsKP Z) limit.2.1 hz
        exact (tail.order z v k j tail.root vj).mp zv
      obtain_dep ⟨a,X,R,ia,src⟩ := diag.model_l Z iα
      obtain_dep ⟨c,C,T,kc,mid⟩ := diag.model_l Z kα
      obtain_dep ⟨e,ie⟩ := diag.map_l Z (linear i k kα ik)
      obtain_dep ⟨d,kd⟩ := diag.map_l Z (linear k j jα kj)
      have old := diag.elementary i j l a X R b Y S edge ia jb src dst
      obtain_dep ⟨u,uC,xu⟩ :=
        (diag.elementary i k e a X R c C T ie ia kc src mid).1.1.2.2 x
          (old.1.1.input_mem_of_pairMember xy)
      have final := diag.elementary k j d c C T b Y S kd kc jb mid dst
      obtain_dep ⟨y',_,uy⟩ := final.1.1.2.2 u uC
      have eq := old.1.1.1.2 x y' y (diag.comp i k j e d l ie kd edge x u y' xu uy) xy
      have zv := (tail.order z v k j tail.root vj).mpr kj
      exact_pack ⟨z,zv,d,u,(maps z v k j d tail.root vj).mpr kd,eq ▸ uy⟩
    · exact after (.inr ki)

/-- 给定已经读取出的新根参数，从原史实际构造它们的全尾史，
    并保留末端的原模型码及新根到末端的原腿。 -/
theorem il_history_tail_l {ω α γ T Q G z k κ₀ J₀ κ J H f : M.Domain}
    (diag : It_diagram_d I ω α T Q G) (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (hz : ∀ x, ¬ M.mem x z) (oγ : M.IsOrdinal γ) (endα : M.SuccessorOf α γ) (hk : M.mem k γ)
    (root : It_map_d G z k f) (kκ : Rd_entry_d κ₀ κ f) (kJ : Rd_entry_d J₀ J f)
    (steps : Il_input_successors_d Z ω α Q G z κ₀ J₀ H) (lim : Il_input_limits_d Z α Q G) :
    ∃ β δ U Q' G' H', M.SuccessorOf β δ ∧ (δ = γ ∨ M.mem δ γ) ∧ δ ≠ z ∧ It_diagram_d I ω β U Q' G' ∧
      (∀ u v, M.mem v β → M.mem u v → Rd_entry_d u v U) ∧
      Il_input_successors_d Z ω β Q' G' z κ J H' ∧ Il_input_limits_d Z β Q' G' ∧
      (∀ b, Rd_entry_d z b Q' ↔ Rd_entry_d k b Q) ∧
      (∀ b, Rd_entry_d δ b Q' ↔ Rd_entry_d γ b Q) ∧
      ∀ l, It_map_d G' z δ l ↔ It_map_d G k γ l := by
  obtain_dep ⟨β,δ,F,endβ,le,tail,tips⟩ := il_ordinal_tail_l Z oγ endα hk hz
  have later : δ ≠ z := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) γ
    ((fn0_function_l (ZF.modelsKP Z) tail.graph).1.2 δ k γ (eq.symm ▸ tail.root) tips ▸ hk)
  obtain_dep ⟨U,Q',G',new,newLinear,rows,maps⟩ := il_tail_diagram_l Z diag linear tail
  obtain_dep ⟨H',after,cover,_⟩ := il_tail_input_l Z diag linear hz tail root kκ kJ steps lim rows maps
  exact_pack ⟨β,δ,U,Q',G',H',endβ,le,later,new,newLinear,after,cover,
    fun b => rows z k b tail.root,fun b => rows δ γ b tips,fun l => maps z δ k γ l tail.root tips⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_RelationHistoryTailInput

section _merged_1_RelationBadTail
/-! # 实际坏下降图的极限缩窗及尾史 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 从小行的实际下降图删除首项。把首项沿极限满覆盖拉回较早行后，
    同一余图就是该行所起真实尾史的严格较小坏窗口。 -/
theorem il_bad_tail_l {ω α γ T Q G z κ₀ J₀ H c X R b Y S f η η' d : M.Domain}
    (hw : M.IsOmega ω) (hz : ∀ x, ¬ M.mem x z) (zw : M.mem z ω)
    (hist : It_diagram_d I ω α T Q G)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (endα : M.SuccessorOf α γ) (limit : M.IsLimitOrdinal γ)
    (steps : Il_input_successors_d Z ω α Q G z κ₀ J₀ H) (lim : Il_input_limits_d Z α Q G)
    (zc : Rd_entry_d z c Q) (src : Smdl_d I c X R) (γb : Rd_entry_d γ b Q) (dst : Smdl_d I b Y S)
    (root : It_map_d G z γ f) (ηf : Rd_entry_d η η' f)
    (κX : M.mem κ₀ X) (JX : M.mem J₀ X)
    (kp : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (ord : (smdl_structure_l I (R := R) src.2.1).IsOrdinal
      ⟨η,(hist.elementary z γ f c X R b Y S root zc γb src dst).1.1.input_mem_of_pairMember ηf⟩)
    (bad : Il_descent0_d ω Y S η' d) :
    ∃ k a C L q g κ J u ζ y e, M.mem k γ ∧ Rd_entry_d k a Q ∧ Smdl_d I a C L ∧
      It_map_d G z k q ∧ It_map_d G k γ g ∧ Rd_entry_d κ₀ κ q ∧ Rd_entry_d J₀ J q ∧
      Rd_entry_d η u q ∧ Rd_entry_d ζ u L ∧
      Rr_truth_d I C L (KP.ord0_m .newest) (fun _ : Fin 1 => ζ) ∧
      Rd_entry_d ζ y g ∧ Rd_entry_d y η' S ∧ Il_descent0_d ω Y S y e ∧
      ∃ β δ U Q' G' H', M.SuccessorOf β δ ∧ (δ = γ ∨ M.mem δ γ) ∧ δ ≠ z ∧ It_diagram_d I ω β U Q' G' ∧
        (∀ i j, M.mem j β → M.mem i j → Rd_entry_d i j U) ∧
        Il_input_successors_d Z ω β Q' G' z κ J H' ∧ Il_input_limits_d Z β Q' G' ∧
        Rd_entry_d z a Q' ∧ Rd_entry_d δ b Q' ∧ It_map_d G' z δ g := by
  have mf := hist.elementary z γ f c X R b Y S root zc γb src dst
  let K := smdl_structure_l I (R := S) dst.2.1
  let η₁ : K.Domain := ⟨η',mf.1.1.output_mem_of_pairMember ηf⟩
  have oη₁ : K.IsOrdinal η₁ := (il_ord_arrow_l Z hw src dst mf kp ηf).mp ord
  have trans x y w (hx : M.mem x Y) (hy : M.mem y Y) (hw' : M.mem w Y)
      (xη : Rd_entry_d x η' S) (yη : Rd_entry_d y η' S) (wη : Rd_entry_d w η' S)
      (xy : Rd_entry_d x y S) (yw : Rd_entry_d y w S) : Rd_entry_d x w S :=
    oη₁.wellOrder.linear.trans ⟨x,hx⟩ xη ⟨y,hy⟩ yη ⟨w,hw'⟩ wη xy yw
  obtain_dep ⟨y,e,hy,_,yη,down⟩ := il_descent0_drop_l Z hw hz zw bad trans
  obtain_dep ⟨k,kγ,g,ζ,kg,ζy⟩ := lim γ b Y S endα.predecessor_mem limit γb dst y hy
  have kα := hist.order.ordinal.transitive γ endα.predecessor_mem k kγ
  obtain_dep ⟨a,C,L,ka,pre⟩ := hist.model_l Z kα
  obtain_dep ⟨q,zq⟩ := il_root_map_l Z hist linear hz ((hist.model_domain z).mpr ⟨c,zc⟩) kα
  have mq := hist.elementary z k q c X R a C L zq zc ka src pre
  have pg := hist.elementary k γ g a C L b Y S kg ka γb pre dst
  obtain_dep ⟨κ,_,kκ⟩ := mq.1.1.2.2 κ₀ κX
  obtain_dep ⟨J,_,kJ⟩ := mq.1.1.2.2 J₀ JX
  obtain_dep ⟨u,uC,ηq⟩ := mq.1.1.2.2 η (mf.1.1.input_mem_of_pairMember ηf)
  obtain_dep ⟨v,_,uv⟩ := pg.1.1.2.2 u uC
  have eq := mf.1.1.1.2 η v η' (hist.comp z k γ q g f zq kg root η u v ηq uv) ηf
  have low := (pg.relation_l I Z hw pre dst ζy (show Rd_entry_d u η' g from eq ▸ uv)).mpr yη
  have ou := (il_ord_arrow_l Z hw src pre mq kp ηq).mp ord
  have hζ := pg.1.1.input_mem_of_pairMember ζy
  have oζ := ou.mem (show (smdl_structure_l I (R := L) pre.2.1).mem ⟨ζ,hζ⟩ ⟨u,uC⟩ from low)
  have cert := (il_ord_native_l Z pre (mq.native_models_l Z hw src pre kp) hζ).mpr oζ
  obtain_dep ⟨β,δ,U,Q',G',H',endβ,le,later,tail,tailLinear,after,cover,first,last,leg⟩ :=
    il_history_tail_l Z hist linear hz limit.1 endα kγ zq kκ kJ steps lim
  exact_pack ⟨k,a,C,L,q,g,κ,J,u,ζ,y,e,kγ,ka,pre,zq,kg,kκ,kJ,ηq,low,cert,ζy,yη,down,
    β,δ,U,Q',G',H',endβ,le,later,tail,tailLinear,after,cover,(first a).mpr ka,(last b).mpr γb,(leg g).mpr kg⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_RelationBadTail

section _merged_2_RelationBadTailPair
/-! # 坏尾窗的严格序数比较送入原大行 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 沿同一原比较方块把小尾史的根界送入大行。得到的值严格小于
    大根界的初等像，并实际落在该行的标记截面。 -/
theorem il_bad_tail_pair_l {ω α T Q G Q' G' A F z i a C L c' X' R' f₀ p η η' u ζ : M.Domain}
    (small : It_diagram_d I ω α T Q G) (large : It_diagram_d I ω α T Q' G')
    (pair : Il_pair_rows_d I α Q G Q' G' A F)
    (ic : M.mem i α) (zp : It_map_d G z i p) (ia : Rd_entry_d i a Q) (mid : Smdl_d I a C L)
    (zc' : Rd_entry_d z c' Q') (src : Smdl_d I c' X' R')
    (zf : Rd_entry_d z f₀ F) (ηf : Rd_entry_d η η' f₀)
    (ηX : M.mem η' X') (ηu : Rd_entry_d η u p) (low : Rd_entry_d ζ u L) (ζC : M.mem ζ C) :
    ∃ b Y S q m f v w, Rd_entry_d i b Q' ∧ Smdl_d I b Y S ∧ It_map_d G' z i q ∧
      Rd_entry_d i m A ∧ Rd_entry_d i f F ∧ Rd_entry_d η' v q ∧ Rd_entry_d u v f ∧
      Rd_entry_d ζ w f ∧ Rd_entry_d w m S ∧ Rd_entry_d w v S := by
  obtain_dep ⟨b,Y,S,ib,dst⟩ := large.model_l Z ic
  obtain_dep ⟨m,im⟩ := (pair.marker_domain i).mp ic
  obtain_dep ⟨f,if'⟩ := (pair.factor_domain i).mp ic
  obtain_dep ⟨q,zq⟩ := large.map_l Z (small.map_bound_l Z zp)
  let eq := large.elementary z i q c' X' R' b Y S zq zc' ib src dst
  obtain_dep ⟨v,_,ηv⟩ := eq.1.1.2.2 η' ηX
  have uv := pair.commute z i p q f₀ f zp zq zf if' η u η' v ηu ηf ηv
  obtain_dep ⟨_,fn,range,rel⟩ := pair.row i m f a C L b Y S im if' ia ib mid dst
  obtain_dep ⟨w,_,ζw⟩ := fn.1.2.2 ζ ζC
  exact_pack ⟨b,Y,S,q,m,f,v,w,ib,dst,zq,im,if',ηv,uv,ζw,(range w).mpr ⟨ζ,ζw⟩,(rel ζ u w v ζw uv).mp low⟩

/-- 把外部良基的较早大行实际坍塌。短尾长属于坍塌模型，且至多等于
    原长度在该模型中的像。严格缩小的窗口界也在同一次坍塌中保持。 -/
theorem il_bad_tail_collapse_l {ω c X R b Y S q γ γ' δ w v : M.Domain}
    (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (src : Smem_d I c X R) (dst : Smdl_d I b Y S)
    (kpY : (smdl_structure_l I (R := S) dst.2.1).Models KP)
    (wf : WellFounded (smdl_structure_l I (R := S) dst.2.1).mem)
    (map : Smap_d I ω c b X Y q) (oγ : M.IsOrdinal γ) (γq : Rd_entry_d γ γ' q)
    (short : δ = γ ∨ M.mem δ γ) (wY : M.mem w Y) (vY : M.mem v Y) (wv : Rd_entry_d w v S) :
    ∃ B F d U g l t u, M.TransitiveSet B ∧ Smem_d I d B U ∧
      Wc_graph_d Y S F ∧ M.IsSetBijectionFromTo I F Y B ∧ Smap_d I ω b d Y B F ∧
      Smap_d I ω c d X B g ∧ Rd_entry_d γ l g ∧ Rd_entry_d w t F ∧ Rd_entry_d v u F ∧
      M.mem δ B ∧ (δ = l ∨ M.mem δ l) ∧ M.mem t u ∧
      (∀ x y, Rd_entry_d x y g ↔ M.mem x X ∧ ∃ z, Rd_entry_d x z q ∧ Rd_entry_d z y F) := by
  classical
  let K := smdl_structure_l I (R := S) dst.2.1
  have ext : Wc_ext_d Y S := fun a ha b hb e => congrArg Subtype.val
    (kpY.1.eq_of_same_members ⟨a,ha⟩ ⟨b,hb⟩ (fun x => e x.val x.property))
  have well : Wf_rel_d Y S := by
    intro E EY ne
    obtain_dep ⟨x,hx⟩ := ne
    have find (a : K.Domain) (acc : Acc K.mem a) : M.mem a.val E →
        ∃ b : K.Domain, M.mem b.val E ∧ ∀ c : K.Domain, M.mem c.val E → ¬ K.mem c b := by
      induction acc with
      | intro a _ ih =>
        intro aE
        by_cases h : ∃ c : K.Domain, M.mem c.val E ∧ K.mem c a
        · obtain_dep ⟨c,cE,ca⟩ := h
          exact ih c ca cE
        · exact ⟨a,aE,fun c cE ca => h ⟨c,cE,ca⟩⟩
    let x₀ : K.Domain := ⟨x,EY x hx⟩
    obtain_dep ⟨a,aE,min⟩ := find x₀ (wf.apply x₀) hx
    exact ⟨a.val,aE,fun b bE ba => min ⟨b,EY b bE⟩ bE ba⟩
  obtain_dep ⟨B,F,_,d,U,tr,hF,bj,tgt,iso,_,_,_⟩ := wc_smaps_l Z hw dst well ext
  obtain_dep ⟨g,gm,read⟩ := smap_comp_l I Z map iso
  obtain_dep ⟨l,lB,γl⟩ := bj.1.1.2.2 γ' (map.1.1.output_mem_of_pairMember γq)
  obtain_dep ⟨t,tB,wt⟩ := bj.1.1.2.2 w wY
  obtain_dep ⟨u,uB,vu⟩ := bj.1.1.2.2 v vY
  have γg := (read γ l).mpr ⟨map.1.1.input_mem_of_pairMember γq,γ',γq,γl⟩
  have ol := gm.ordinal_l Z hw trX tr src tgt γg oγ
  have sub := gm.ordinal_le_l Z hw trX tr src tgt γg oγ
  have short' : δ = l ∨ M.mem δ l := by
    rcases short with eq | hδ
    · rw [eq]
      rcases oγ.trichotomy Z.1 ol (KP.difference_exists_d (ZF.modelsKP Z))
        (KP.intersection_exists_d (ZF.modelsKP Z) γ l) with same | below | above
      · exact .inl (Z.1.eq_of_same_members γ l same)
      · exact .inr below
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) l (sub l above)).elim
    · exact .inr (sub δ hδ)
  have δB := short'.elim (fun eq => eq.symm ▸ lB) (tr l lB δ)
  have tu := ((tgt.2 t u).mp ((iso.relation_l I Z hw dst tgt.1 wt vu).mp wv)).2.2
  exact_pack ⟨B,F,d,U,g,l,t,u,tr,tgt,hF,bj,iso,gm,γg,wt,vu,δB,short',tu,read⟩

/-- 同一次大行坍塌把小行精确识别为标记集合的全部成员。
    小行的原比较图与大行坍塌图复合，直接给出尾史重定根需要的同构。 -/
theorem Il_pair_rows_d.collapsed_cut_l {ω α Q G Q' G' A F i a C L b Y S m f d N U p H e T : M.Domain}
    (pair : Il_pair_rows_d I α Q G Q' G' A F) (hw : M.IsOmega ω)
    (im : Rd_entry_d i m A) (if₀ : Rd_entry_d i f F)
    (ia : Rd_entry_d i a Q) (ib : Rd_entry_d i b Q') (src : Smdl_d I a C L) (large : Smdl_d I b Y S)
    (dst : Smem_d I d N U) (trN : M.TransitiveSet N)
    (collapse : Smap_d I ω b d Y N p) (onto : M.IsSetBijectionFromTo I p Y N)
    (mh : Rd_entry_d m H p) (root : Smem_d I e H T) :
    ∃ g, M.IsSetBijectionFromTo I g C H ∧ Smap_d I ω a e C H g ∧
      ∀ x y, Rd_entry_d x y g ↔ ∃ z, Rd_entry_d x z f ∧ Rd_entry_d z y p := by
  obtain_dep ⟨_,fn,range,rel⟩ := pair.row i m f a C L b Y S im if₀ ia ib src large
  obtain_dep ⟨g,gg,read⟩ := ZF.exists_compositionFunction Z I fn.1 collapse.1.1
  have into x z y (xz : Rd_entry_d x z f) (zy : Rd_entry_d z y p) : M.mem y H :=
    ((dst.2 y H).mp ((collapse.relation_l I Z hw large dst.1 zy mh).mp ((range z).mpr ⟨x,xz⟩))).2.2
  have fg : M.IsSetFunctionFromTo I g C H := ⟨gg.1,gg.2.1,fun x hx => by
    obtain_dep ⟨y,_,xy⟩ := gg.2.2 x hx
    obtain_dep ⟨_,z,xz,zy⟩ := (read x y).mp xy
    exact ⟨y,into x z y xz zy,xy⟩⟩
  have bj : M.IsSetBijectionFromTo I g C H := by
    refine ⟨⟨fg,?_⟩,?_⟩
    · intro x y w xw yw
      obtain_dep ⟨_,s,xs,sw⟩ := (read x w).mp xw
      obtain_dep ⟨_,t,yt,tw⟩ := (read y w).mp yw
      exact fn.2 x y s xs ((onto.1.2 s t w sw tw).symm ▸ yt)
    · intro y hy
      have hN := collapse.1.1.output_mem_of_pairMember mh
      have yN := trN H hN y hy
      obtain_dep ⟨z,_,zy⟩ := onto.2 y yN
      have zm := (collapse.relation_l I Z hw large dst.1 zy mh).mpr ((dst.2 y H).mpr ⟨yN,hN,hy⟩)
      obtain_dep ⟨x,xz⟩ := (range z).mp zm
      have hx := fn.1.input_mem_of_pairMember xz
      exact ⟨x,hx,(read x y).mpr ⟨hx,z,xz,zy⟩⟩
  have preserves x y a b (xa : Rd_entry_d x a g) (yb : Rd_entry_d y b g) :
      Rd_entry_d x y L ↔ Rd_entry_d a b T := by
    obtain_dep ⟨_,s,xs,sa⟩ := (read x a).mp xa
    obtain_dep ⟨_,t,yt,tb⟩ := (read y b).mp yb
    have high : Rd_entry_d a b U ↔ M.mem a b := (dst.2 a b).trans
      (⟨fun h => h.2.2,fun h => ⟨collapse.1.1.output_mem_of_pairMember sa,collapse.1.1.output_mem_of_pairMember tb,h⟩⟩)
    have low : M.mem a b ↔ Rd_entry_d a b T :=
      ⟨fun h => (root.2 a b).mpr ⟨fg.output_mem_of_pairMember xa,fg.output_mem_of_pairMember yb,h⟩,
        fun h => ((root.2 a b).mp h).2.2⟩
    exact (rel x y s t xs yt).trans ((collapse.relation_l I Z hw large dst.1 sa tb).trans (high.trans low))
  exact ⟨g,bj,smap_of_iso_l I Z hw src root.1 bj preserves,fun x y => (read x y).trans
    ⟨And.right,fun ⟨z,xz,zy⟩ => ⟨fn.1.input_mem_of_pairMember xz,z,xz,zy⟩⟩⟩

/-- 大根中的窗口若被原标记截面包含，原初等图保留这个包含。
    末行的实际下降图因此可以逐值沿原比较图拉回小行。 -/
theorem il_pair_descent_reflect_l {ω B Q G Q' G' A F i c X R b Y S c₀ X₀ R₀ p m f m₀ η₀ η v d : M.Domain}
    (hw : M.IsOmega ω) (pair : Il_pair_rows_d I B Q G Q' G' A F)
    (ic : Rd_entry_d i c Q) (ib : Rd_entry_d i b Q') (mx : Smdl_d I c X R) (my : Smdl_d I b Y S)
    (im : Rd_entry_d i m A) (if₀ : Rd_entry_d i f F)
    (src : Smdl_d I c₀ X₀ R₀) (map : Smap_d I ω c₀ b X₀ Y p)
    (ηp : Rd_entry_d η₀ v p) (mp : Rd_entry_d m₀ m p)
    (inside : ∀ x, M.mem x X₀ → Rd_entry_d x η₀ R₀ → Rd_entry_d x m₀ R₀)
    (ηf : Rd_entry_d η v f) (bad : Il_descent0_d ω Y S v d) :
    ∃ g, Il_descent0_d ω X R η g ∧
      ∀ n x, Rd_entry_d n x g ↔ M.mem n ω ∧ ∃ y, Rd_entry_d n y d ∧ Rd_entry_d x y f := by
  obtain_dep ⟨_,fn,onto,rel⟩ := pair.row i m f c X R b Y S im if₀ ic ib mx my
  let K₀ := smdl_structure_l I (R := R₀) src.2.1
  let K := smdl_structure_l I (R := S) my.2.1
  let a₀ : K₀.Domain := ⟨η₀,map.1.1.input_mem_of_pairMember ηp⟩
  let b₀ : K₀.Domain := ⟨m₀,map.1.1.input_mem_of_pairMember mp⟩
  let a : K.Domain := ⟨v,map.1.1.output_mem_of_pairMember ηp⟩
  let b' : K.Domain := ⟨m,map.1.1.output_mem_of_pairMember mp⟩
  let ρ : Env K₀ 2 := ⟨Fin.cases a₀ (fun _ => b₀),fun _ => a₀⟩
  let ρ' : Env K 2 := ⟨Fin.cases a (fun _ => b'),fun _ => a⟩
  let φ : Formula 1 2 := Formula.forallMem (.bound 0) (.mem .newest (.bound 2))
  have closed : φ.FreeClosed := by
    decide
  have assignments : ∀ k, Rd_entry_d (ρ.bound k).val (ρ'.bound k).val p :=
    Fin.cases ηp (fun k => Fin.cases mp (fun k => Fin.elim0 k) k)
  have transport := smap_source_l I Z hw src my map φ closed ρ ρ' assignments
  have old : Formula.satisfies ρ φ := by
    apply (Formula.satisfies_forallMem_iff ..).mpr
    intro x hx
    exact inside x.val x.property hx
  have sub y (yY : M.mem y Y) (yv : Rd_entry_d y v S) : Rd_entry_d y m S :=
    (Formula.satisfies_forallMem_iff ..).mp (transport.mp old) ⟨y,yY⟩ yv
  let σ : Env M 3 := ⟨fun k => [Y,d,f].get k,fun _ => d⟩
  let ψ : BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2) <|
      .conj (rd_entry0_m (.bound 2) .newest (.bound 4)) (rd_entry0_m (.bound 1) .newest (.bound 5)) }
  have spec n x : ψ.denote σ n x ↔ ∃ y, M.mem y Y ∧ Rd_entry_d n y d ∧ Rd_entry_d x y f := by
    simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨g,gg,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ σ (source := ω) (target := X)
    (fun n nw => by
      obtain_dep ⟨y,hy,ny⟩ := bad.1.2.1 n nw
      obtain_dep ⟨x,xy⟩ := (onto y).mp (sub y hy (bad.2.1 n nw y hy ny))
      exact ⟨x,(spec n x).mpr ⟨y,hy,ny,xy⟩⟩)
    (fun n nw x x' hx hx' => by
      obtain_dep ⟨y,hy,ny,xy⟩ := (spec n x).mp hx
      obtain_dep ⟨y',hy',ny',xy'⟩ := (spec n x').mp hx'
      have eq := bad.1.2.2 n nw y hy y' hy' ny ny'
      exact fn.2 x x' y xy (eq.symm ▸ xy'))
    (fun n x _ hx => ((spec n x).mp hx).elim fun _ h => fn.1.input_mem_of_pairMember h.2.2)
  have value n x : Rd_entry_d n x g ↔ M.mem n ω ∧ ∃ y, Rd_entry_d n y d ∧ Rd_entry_d x y f :=
    (read n x).trans (and_congr_right fun _ => (spec n x).trans ⟨
      fun ⟨y,_,ny,xy⟩ => ⟨y,ny,xy⟩,fun ⟨y,ny,xy⟩ => ⟨y,(bad.1.bound_l ny).2,ny,xy⟩⟩)
  refine ⟨g,⟨fn0_of_function_l (ZF.modelsKP Z) gg,?_,?_⟩,value⟩
  · intro n nw x _ nx
    obtain_dep ⟨_,y,ny,xy⟩ := (value n x).mp nx
    exact (rel x η y v xy ηf).mpr (bad.2.1 n nw y (bad.1.bound_l ny).2 ny)
  · intro n nw j jw succ x _ x' _ nx jx
    obtain_dep ⟨_,y,ny,xy⟩ := (value n x).mp nx
    obtain_dep ⟨_,y',jy,xy'⟩ := (value j x').mp jx
    exact (rel x' x y' y xy' xy).mpr
      (bad.2.2 n nw j jw succ y (bad.1.bound_l ny).2 y' (bad.1.bound_l jy).2 ny jy)

end YesMetaZFC.SetTheory.Pmax
end _merged_2_RelationBadTailPair
