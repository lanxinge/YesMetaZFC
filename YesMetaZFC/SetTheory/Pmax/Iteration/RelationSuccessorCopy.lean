import YesMetaZFC.SetTheory.Pmax.Iteration.RelationCoordinateTrace
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationGenericRecode
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationUltrapowerSyntax

/-! # 原后继在任意源与末行换码下保持 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)
local notation "kp" => ZF.modelsKP Z

/-- 原正集滤子在源行的实际双射下给出完整的目标泛型证书。 -/
theorem il_pos_generic_recode_l {ω c X R d Y S π κ τ J K q H : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d I c X R) (dst : Smdl_d I d Y S)
    (map : Smap_d I ω c d X Y π) (bij : M.IsSetBijectionFromTo I π X Y)
    (kk : Rd_entry_d κ τ π) (jj : Rd_entry_d J K π)
    (kx : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (h : Il_pos_generic_d X R κ J q H) :
    ∃ q' H', Il_pos_generic_d Y S τ K q' H' ∧
      (∀ y, M.mem y H' ↔ ∃ x, M.mem x H ∧ Rd_entry_d x y π) ∧
      ∀ x y, Rd_entry_d x y π → (M.mem x H ↔ M.mem y H') := by
  let N := smdl_structure_l I (R := R) src.2.1
  let P := smdl_structure_l I (R := S) dst.2.1
  have kY := map.native_models_l Z hw src dst kx
  have ext : Rf_ext_d I Y S := fun x hx y hy h => congrArg Subtype.val
    (kY.1.eq_of_same_members (⟨x,hx⟩ : P.Domain) ⟨y,hy⟩ (fun z => h z.val z.property))
  obtain ⟨p,r,rq,hX,pos,order,g⟩ := il_pos_generic_read_l Z src kx
    (bij.1.1.input_mem_of_pairMember kk) (bij.1.1.input_mem_of_pairMember jj) h
  obtain ⟨v,vY,pv⟩ := bij.1.1.2.2 p.val p.property
  let a : P.Domain := ⟨v,vY⟩
  let ξ : Env N 3 := ⟨fun i => [p,⟨J,bij.1.1.input_mem_of_pairMember jj⟩,⟨κ,bij.1.1.input_mem_of_pairMember kk⟩].get i,
    fun _ => p⟩
  let η : Env P 3 := ⟨fun i => [a,⟨K,bij.1.1.output_mem_of_pairMember jj⟩,⟨τ,bij.1.1.output_mem_of_pairMember kk⟩].get i,
    fun _ => a⟩
  let φ := id_pos_carrier_m (.bound (2 : Fin 3)) (.bound 1) .newest
  have mapped := smap_source_l I Z hw src dst map φ
    (id_pos_carrier_m_freeClosed _ _ _ rfl rfl rfl) ξ η
    (Fin.cases pv (Fin.cases jj (Fin.cases kk (fun i : Fin 0 => Fin.elim0 i))))
  have pc := (id_pos_carrier_sat_l η (.bound 2) (.bound 1) .newest).mp
    (mapped.mp ((id_pos_carrier_sat_l ξ (.bound 2) (.bound 1) .newest).mpr pos))
  obtain ⟨r',order',_,_⟩ := id_quotient_order_l kY a
  obtain ⟨H',hY,read,paired,lift⟩ := il_ideal_generic_iso_l Z hw src dst map bij kk jj ext hX p r pos order g
  have gen := (il_pos_generic_iff_l Z dst ⟨τ,bij.1.1.output_mem_of_pairMember kk⟩
    ⟨K,bij.1.1.output_mem_of_pairMember jj⟩ a r' order').mpr ⟨hY,pc,lift a r' pc order'⟩
  exact ⟨a.val,H',gen,read,paired⟩

/-- 同时换码后继的源行与末行。新商取新源临界元素的真实成员截面，
    滤子逐点沿源双射运输，所得原后继箭头逐项等于两端双射下的换码。 -/
theorem il_succ_recode_l
    {ω c X R d Y S π κ τ J K H a₀ B₀ T₀ j₀ a₁ B₁ T₁ σ : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d I c X R) (dst : Smdl_d I d Y S)
    (map : Smap_d I ω c d X Y π) (bij : M.IsSetBijectionFromTo I π X Y)
    (kk : Rd_entry_d κ τ π) (jj : Rd_entry_d J K π)
    (kx : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (th : Sc_theory_d I ω X R) (un : Sc_uniform_d I ω X R κ)
    (tgt : Smdl_d I a₁ B₁ T₁) (out : Smap_d I ω a₀ a₁ B₀ B₁ σ)
    (outBij : M.IsSetBijectionFromTo I σ B₀ B₁)
    (h : Il_succ_d I ω c X R κ J H a₀ B₀ T₀ j₀) :
    ∃ H' j₁, Il_succ_d I ω d Y S τ K H' a₁ B₁ T₁ j₁ ∧
      (∀ y, M.mem y H' ↔ ∃ x, M.mem x H ∧ Rd_entry_d x y π) ∧
      ∀ x' y', Rd_entry_d x' y' j₁ ↔
        ∃ x y, Rd_entry_d x x' π ∧ Rd_entry_d x y j₀ ∧ Rd_entry_d y y' σ := by
  obtain ⟨_,oldArrow⟩ := h.arrow_l Z
  obtain ⟨q,E,t,A,U,a,F,p,B,T,j,ν,gen,power,_,νbij,νelem,oldComp⟩ := h
  have κX := bij.1.1.input_mem_of_pairMember kk
  have τY := bij.1.1.output_mem_of_pairMember kk
  have kY := map.native_models_l Z hw src dst kx
  have ext : Rf_ext_d I X R := fun x hx y hy eq => congrArg Subtype.val
    (kx.1.eq_of_same_members ⟨x,hx⟩ ⟨y,hy⟩ (fun z => eq z.val z.property))
  have extY := map.extensional_l Z hw src dst ext
  have thY := th.map_l I Z hw src dst map
  have unY := il_uniform_image_l Z hw src dst ext extY map kk un
  obtain ⟨ft,bd,ot,old,read,oldUlt⟩ := il_rel_ultra_read_l Z hw src κX kx th un power
  obtain ⟨q',H',gen',filterImg,paired⟩ := il_pos_generic_recode_l Z hw src dst map bij kk jj kx gen
  obtain ⟨D,u,cut,fu,idu⟩ := il_domain_coordinates_l Z (κ := τ) dst
  obtain ⟨b,fb,onto,bpi⟩ := il_coordinate_map_l Z hw src dst map bij kk (fn0_function_l kp ft) bd ot cut
  have chart s x y z (sx : Rd_entry_d s x t) (sy : Rd_entry_d s y b) (yz : Rd_entry_d y z u) : Rd_entry_d x z π :=
    ((idu y z).mp yz).2 ▸ bpi s x y sx sy
  have ud s y (sy : Rd_entry_d s y u) : Rd_entry_d y τ S := by
    obtain ⟨hs,rfl⟩ := (idu s y).mp sy
    exact (cut s).mp hs
  have uonto y (hy : Rd_entry_d y τ S) : ∃ s, Rd_entry_d s y u := ⟨y,(idu y y).mpr ⟨(cut y).mpr hy,rfl⟩⟩
  obtain ⟨A',U',sets,ultra,traces,meas⟩ := il_trace_recode_l Z bij
    (fun _ _ _ _ xx aa => map.relation_l I Z hw src dst xx aa) ft fu (fn0_of_function_l kp fb)
    (fun x hx => (onto x hx).imp fun _ h => h.2)
    chart gen.2.1 gen'.2.1 paired power.2.2.2.1 read old
  let N := smdl_structure_l I (R := S) dst.2.1
  let l : N.Domain := ⟨τ,τY⟩
  obtain ⟨G,family,all⟩ := smdl_function_family_l Z dst extY l fu ud
  let ξ : Env N 0 := ⟨Fin.elim0,fun _ => l⟩
  obtain ⟨Y₀,g,gg,_⟩ := sc_constant_raw_l kY.1 ξ (thY.algebra dst.2.1 ξ) l l
  have ne : ∃ g, M.mem g G := (all Y₀ g gg).imp fun _ h => h.1
  obtain ⟨a',p',B',T',model⟩ := rp_model_exists_l I Z ultra.base (fun g hg => ((family g).mp hg).1) ne S
  obtain ⟨j',elem,rows⟩ := rc_constant_embedding_l Z hw dst extY thY l unY fu ud sets ultra family model
  have repr := (rc_family_native_l I dst.2.1 kY.1 l fu).mpr family
  have power' : Il_rel_ultra_d I ω d Y S τ H' D u A' U' a' G p' B' T' j' :=
    ⟨fu,ud,uonto,sets,ultra,traces,repr,model,elem,rows⟩
  obtain ⟨_,_,_,_,_,newUlt⟩ := il_rel_ultra_read_l Z hw dst τY kY thY unY power'
  obtain ⟨_,e,_,eb,ee,_,_,comm⟩ := il_rel_ult_iso_l Z hw src dst map bij kk ext ft fu bd ud ot uonto fb onto
    (fun s s' x x' ss sx s'x' => chart s x s' x' sx ss s'x') old.base ultra.base meas oldUlt newUlt
  obtain ⟨e₀,e₀b,e₀'⟩ := ZF.exists_inverseBijectionWithPairs Z I eb
  have e₀e := smap_of_iso_l I Z hw model.code oldUlt.model.code e₀b (fun x y s t xs yt =>
    (ee.relation_l I Z hw oldUlt.model.code model.code ((e₀' x s).mp xs) ((e₀' y t).mp yt)).symm)
  obtain ⟨f,fe,fs⟩ := smap_comp_l I Z e₀e νelem
  obtain ⟨ν',ν'e,ν's⟩ := smap_comp_l I Z fe out
  have surj y (hy : M.mem y B₁) : ∃ x, M.mem x B' ∧ Rd_entry_d x y ν' := by
    obtain ⟨z,hz,zy⟩ := outBij.2 y hy
    obtain ⟨u,hu,uz⟩ := νbij.2 z hz
    obtain ⟨x,hx,xu⟩ := e₀b.2 u hu
    exact ⟨x,hx,(ν's x y).mpr ⟨hx,z,(fs x z).mpr ⟨hx,u,xu,uz⟩,zy⟩⟩
  obtain ⟨j₁,je,jc⟩ := it_comp_elementary_l Z elem ν'e
  have square x x' y y' (xx : Rd_entry_d x x' π) (xy : Rd_entry_d x y j₀) (yy : Rd_entry_d y y' σ) :
      Rd_entry_d x' y' j₁ := by
    obtain ⟨z,xz,zy⟩ := (oldComp.2 x y).mp xy
    obtain ⟨u,uB,x'u⟩ := elem.1.1.2.2 x' (bij.1.1.output_mem_of_pairMember xx)
    have zu := comm x x' z u xx xz x'u
    have uy := (fs u y).mpr ⟨uB,z,(e₀' u z).mpr zu,zy⟩
    exact (jc.2 x' y').mpr ⟨u,x'u,(ν's u y').mpr ⟨uB,y,uy,yy⟩⟩
  refine ⟨H',j₁,⟨q',D,u,A',U',a',G,p',B',T',j',ν',gen',power',tgt,⟨ν'e.1,surj⟩,ν'e,jc⟩,
    filterImg,fun x' y' => ⟨?_,?_⟩⟩
  · intro xy
    obtain ⟨x,hx,xx⟩ := bij.2 x' (je.1.1.input_mem_of_pairMember xy)
    obtain ⟨y,hy,xy₀⟩ := oldArrow.1.1.2.2 x hx
    obtain ⟨z,_,yz⟩ := outBij.1.1.2.2 y hy
    exact ⟨x,y,xx,xy₀,je.1.1.1.2 x' z y' (square x x' y z xx xy₀ yz) xy ▸ yz⟩
  · rintro ⟨x,y,xx,xy,yy⟩
    exact square x x' y y' xx xy yy

end YesMetaZFC.SetTheory.Pmax
