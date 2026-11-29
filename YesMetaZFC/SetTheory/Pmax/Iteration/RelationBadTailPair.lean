import YesMetaZFC.SetTheory.Pmax.Iteration.RelationBadTail
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationLimit
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.Model.SetTheory.Embedding.Range
import YesMetaZFC.Model.SetTheory.Relations.Collapse

/-! # 坏尾窗的严格序数比较送入原大行 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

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
  obtain ⟨b,Y,S,ib,dst⟩ := large.model_l Z ic
  obtain ⟨m,im⟩ := (pair.marker_domain i).mp ic
  obtain ⟨f,if'⟩ := (pair.factor_domain i).mp ic
  obtain ⟨q,zq⟩ := large.map_l Z (small.map_bound_l Z zp)
  let eq := large.elementary z i q c' X' R' b Y S zq zc' ib src dst
  obtain ⟨v,_,ηv⟩ := eq.1.1.2.2 η' ηX
  have uv := pair.commute z i p q f₀ f zp zq zf if' η u η' v ηu ηf ηv
  obtain ⟨_,fn,range,rel⟩ := pair.row i m f a C L b Y S im if' ia ib mid dst
  obtain ⟨w,_,ζw⟩ := fn.1.2.2 ζ ζC
  exact ⟨b,Y,S,q,m,f,v,w,ib,dst,zq,im,if',ηv,uv,ζw,(range w).mpr ⟨ζ,ζw⟩,(rel ζ u w v ζw uv).mp low⟩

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
    obtain ⟨x,hx⟩ := ne
    have find (a : K.Domain) (acc : Acc K.mem a) : M.mem a.val E →
        ∃ b : K.Domain, M.mem b.val E ∧ ∀ c : K.Domain, M.mem c.val E → ¬ K.mem c b := by
      induction acc with
      | intro a _ ih =>
        intro aE
        by_cases h : ∃ c : K.Domain, M.mem c.val E ∧ K.mem c a
        · obtain ⟨c,cE,ca⟩ := h
          exact ih c ca cE
        · exact ⟨a,aE,fun c cE ca => h ⟨c,cE,ca⟩⟩
    let x₀ : K.Domain := ⟨x,EY x hx⟩
    obtain ⟨a,aE,min⟩ := find x₀ (wf.apply x₀) hx
    exact ⟨a.val,aE,fun b bE ba => min ⟨b,EY b bE⟩ bE ba⟩
  obtain ⟨B,F,_,d,U,tr,hF,bj,tgt,iso,_,_,_⟩ := wc_smaps_l Z hw dst well ext
  obtain ⟨g,gm,read⟩ := smap_comp_l I Z map iso
  obtain ⟨l,lB,γl⟩ := bj.1.1.2.2 γ' (map.1.1.output_mem_of_pairMember γq)
  obtain ⟨t,tB,wt⟩ := bj.1.1.2.2 w wY
  obtain ⟨u,uB,vu⟩ := bj.1.1.2.2 v vY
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
  exact ⟨B,F,d,U,g,l,t,u,tr,tgt,hF,bj,iso,gm,γg,wt,vu,δB,short',tu,read⟩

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
  obtain ⟨_,fn,range,rel⟩ := pair.row i m f a C L b Y S im if₀ ia ib src large
  obtain ⟨g,gg,read⟩ := ZF.exists_compositionFunction Z I fn.1 collapse.1.1
  have into x z y (xz : Rd_entry_d x z f) (zy : Rd_entry_d z y p) : M.mem y H :=
    ((dst.2 y H).mp ((collapse.relation_l I Z hw large dst.1 zy mh).mp ((range z).mpr ⟨x,xz⟩))).2.2
  have fg : M.IsSetFunctionFromTo I g C H := ⟨gg.1,gg.2.1,fun x hx => by
    obtain ⟨y,_,xy⟩ := gg.2.2 x hx
    obtain ⟨_,z,xz,zy⟩ := (read x y).mp xy
    exact ⟨y,into x z y xz zy,xy⟩⟩
  have bj : M.IsSetBijectionFromTo I g C H := by
    refine ⟨⟨fg,?_⟩,?_⟩
    · intro x y w xw yw
      obtain ⟨_,s,xs,sw⟩ := (read x w).mp xw
      obtain ⟨_,t,yt,tw⟩ := (read y w).mp yw
      exact fn.2 x y s xs ((onto.1.2 s t w sw tw).symm ▸ yt)
    · intro y hy
      have hN := collapse.1.1.output_mem_of_pairMember mh
      have yN := trN H hN y hy
      obtain ⟨z,_,zy⟩ := onto.2 y yN
      have zm := (collapse.relation_l I Z hw large dst.1 zy mh).mpr ((dst.2 y H).mpr ⟨yN,hN,hy⟩)
      obtain ⟨x,xz⟩ := (range z).mp zm
      have hx := fn.1.input_mem_of_pairMember xz
      exact ⟨x,hx,(read x y).mpr ⟨hx,z,xz,zy⟩⟩
  have preserves x y a b (xa : Rd_entry_d x a g) (yb : Rd_entry_d y b g) :
      Rd_entry_d x y L ↔ Rd_entry_d a b T := by
    obtain ⟨_,s,xs,sa⟩ := (read x a).mp xa
    obtain ⟨_,t,yt,tb⟩ := (read y b).mp yb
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
  obtain ⟨_,fn,onto,rel⟩ := pair.row i m f c X R b Y S im if₀ ic ib mx my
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
    body := Formula.existsMem (.bound 2) <|
      .conj (rd_entry0_m (.bound 2) .newest (.bound 4)) (rd_entry0_m (.bound 1) .newest (.bound 5)) }
  have spec n x : ψ.denote σ n x ↔ ∃ y, M.mem y Y ∧ Rd_entry_d n y d ∧ Rd_entry_d x y f := by
    simp only [ψ,BinarySchema.denote,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain ⟨g,gg,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ σ (source := ω) (target := X)
    (fun n nw => by
      obtain ⟨y,hy,ny⟩ := bad.1.2.1 n nw
      obtain ⟨x,xy⟩ := (onto y).mp (sub y hy (bad.2.1 n nw y hy ny))
      exact ⟨x,(spec n x).mpr ⟨y,hy,ny,xy⟩⟩)
    (fun n nw x x' hx hx' => by
      obtain ⟨y,hy,ny,xy⟩ := (spec n x).mp hx
      obtain ⟨y',hy',ny',xy'⟩ := (spec n x').mp hx'
      have eq := bad.1.2.2 n nw y hy y' hy' ny ny'
      exact fn.2 x x' y xy (eq.symm ▸ xy'))
    (fun n x _ hx => ((spec n x).mp hx).elim fun _ h => fn.1.input_mem_of_pairMember h.2.2)
  have value n x : Rd_entry_d n x g ↔ M.mem n ω ∧ ∃ y, Rd_entry_d n y d ∧ Rd_entry_d x y f :=
    (read n x).trans (and_congr_right fun _ => (spec n x).trans ⟨
      fun ⟨y,_,ny,xy⟩ => ⟨y,ny,xy⟩,fun ⟨y,ny,xy⟩ => ⟨y,(bad.1.bound_l ny).2,ny,xy⟩⟩)
  refine ⟨g,⟨fn0_of_function_l (ZF.modelsKP Z) gg,?_,?_⟩,value⟩
  · intro n nw x _ nx
    obtain ⟨_,y,ny,xy⟩ := (value n x).mp nx
    exact (rel x η y v xy ηf).mpr (bad.2.1 n nw y (bad.1.bound_l ny).2 ny)
  · intro n nw j jw succ x _ x' _ nx jx
    obtain ⟨_,y,ny,xy⟩ := (value n x).mp nx
    obtain ⟨_,y',jy,xy'⟩ := (value j x').mp jx
    exact (rel x' x y' y xy' xy).mpr
      (bad.2.2 n nw j jw succ y (bad.1.bound_l ny).2 y' (bad.1.bound_l jy).2 ny jy)

end YesMetaZFC.SetTheory.Pmax
