import YesMetaZFC.SetTheory.Pmax.Iteration.RelationCoordinateTrace
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationGenericRecode
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationUltrapowerSyntax
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryNumericRows

section _merged_0_RelationSuccessorCopy
/-! # 原后继在任意源与末行换码下保持 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "kp" => ZF.modelsKP Z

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
  obtain_dep ⟨p,r,rq,hX,pos,order,g⟩ := il_pos_generic_read_l Z src kx
    (bij.1.1.input_mem_of_pairMember kk) (bij.1.1.input_mem_of_pairMember jj) h
  obtain_dep ⟨v,vY,pv⟩ := bij.1.1.2.2 p.val p.property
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
  obtain_dep ⟨r',order',_,_⟩ := id_quotient_order_l kY a
  obtain_dep ⟨H',hY,read,paired,lift⟩ := il_ideal_generic_iso_l Z hw src dst map bij kk jj ext hX p r pos order g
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
  obtain_dep ⟨_,oldArrow⟩ := h.arrow_l Z
  obtain_dep ⟨q,E,t,A,U,a,F,p,B,T,j,ν,gen,power,_,νbij,νelem,oldComp⟩ := h
  have κX := bij.1.1.input_mem_of_pairMember kk
  have τY := bij.1.1.output_mem_of_pairMember kk
  have kY := map.native_models_l Z hw src dst kx
  have ext : Rf_ext_d I X R := fun x hx y hy eq => congrArg Subtype.val
    (kx.1.eq_of_same_members ⟨x,hx⟩ ⟨y,hy⟩ (fun z => eq z.val z.property))
  have extY := map.extensional_l Z hw src dst ext
  have thY := th.map_l I Z hw src dst map
  have unY := il_uniform_image_l Z hw src dst ext extY map kk un
  obtain_dep ⟨ft,bd,ot,old,read,oldUlt⟩ := il_rel_ultra_read_l Z hw src κX kx th un power
  obtain_dep ⟨q',H',gen',filterImg,paired⟩ := il_pos_generic_recode_l Z hw src dst map bij kk jj kx gen
  obtain_dep ⟨D,u,cut,fu,idu⟩ := il_domain_coordinates_l Z (κ := τ) dst
  obtain_dep ⟨b,fb,onto,bpi⟩ := il_coordinate_map_l Z hw src dst map bij kk (fn0_function_l kp ft) bd ot cut
  have chart s x y z (sx : Rd_entry_d s x t) (sy : Rd_entry_d s y b) (yz : Rd_entry_d y z u) : Rd_entry_d x z π :=
    ((idu y z).mp yz).2 ▸ bpi s x y sx sy
  have ud s y (sy : Rd_entry_d s y u) : Rd_entry_d y τ S := by
    obtain ⟨hs,rfl⟩ := (idu s y).mp sy
    exact (cut s).mp hs
  have uonto y (hy : Rd_entry_d y τ S) : ∃ s, Rd_entry_d s y u := ⟨y,(idu y y).mpr ⟨(cut y).mpr hy,rfl⟩⟩
  obtain_dep ⟨A',U',sets,ultra,traces,meas⟩ := il_trace_recode_l Z bij
    (fun _ _ _ _ xx aa => map.relation_l I Z hw src dst xx aa) ft fu (fn0_of_function_l kp fb)
    (fun x hx => (onto x hx).imp fun _ h => h.2)
    chart gen.2.1 gen'.2.1 paired power.2.2.2.1 read old
  let N := smdl_structure_l I (R := S) dst.2.1
  let l : N.Domain := ⟨τ,τY⟩
  obtain_dep ⟨G,family,all⟩ := smdl_function_family_l Z dst extY l fu ud
  let ξ : Env N 0 := ⟨Fin.elim0,fun _ => l⟩
  obtain_dep ⟨Y₀,g,gg,_⟩ := sc_constant_raw_l kY.1 ξ (thY.algebra dst.2.1 ξ) l l
  have ne : ∃ g, M.mem g G := (all Y₀ g gg).imp fun _ h => h.1
  obtain_dep ⟨a',p',B',T',model⟩ := rp_model_exists_l I Z ultra.base (fun g hg => ((family g).mp hg).1) ne S
  obtain_dep ⟨j',elem,rows⟩ := rc_constant_embedding_l Z hw dst extY thY l unY fu ud sets ultra family model
  have repr := (rc_family_native_l I dst.2.1 kY.1 l fu).mpr family
  have power' : Il_rel_ultra_d I ω d Y S τ H' D u A' U' a' G p' B' T' j' :=
    ⟨fu,ud,uonto,sets,ultra,traces,repr,model,elem,rows⟩
  obtain_dep ⟨_,_,_,_,_,newUlt⟩ := il_rel_ultra_read_l Z hw dst τY kY thY unY power'
  obtain_dep ⟨_,e,_,eb,ee,_,_,comm⟩ := il_rel_ult_iso_l Z hw src dst map bij kk ext ft fu bd ud ot uonto fb onto
    (fun s s' x x' ss sx s'x' => chart s x s' x' sx ss s'x') old.base ultra.base meas oldUlt newUlt
  obtain_dep ⟨e₀,e₀b,e₀'⟩ := ZF.exists_inverseBijectionWithPairs Z I eb
  have e₀e := smap_of_iso_l I Z hw model.code oldUlt.model.code e₀b (fun x y s t xs yt =>
    (ee.relation_l I Z hw oldUlt.model.code model.code ((e₀' x s).mp xs) ((e₀' y t).mp yt)).symm)
  obtain_dep ⟨f,fe,fs⟩ := smap_comp_l I Z e₀e νelem
  obtain_dep ⟨ν',ν'e,ν's⟩ := smap_comp_l I Z fe out
  have surj y (hy : M.mem y B₁) : ∃ x, M.mem x B' ∧ Rd_entry_d x y ν' := by
    obtain_dep ⟨z,hz,zy⟩ := outBij.2 y hy
    obtain_dep ⟨u,hu,uz⟩ := νbij.2 z hz
    obtain_dep ⟨x,hx,xu⟩ := e₀b.2 u hu
    exact ⟨x,hx,(ν's x y).mpr ⟨hx,z,(fs x z).mpr ⟨hx,u,xu,uz⟩,zy⟩⟩
  obtain_dep ⟨j₁,je,jc⟩ := it_comp_elementary_l Z elem ν'e
  have square x x' y y' (xx : Rd_entry_d x x' π) (xy : Rd_entry_d x y j₀) (yy : Rd_entry_d y y' σ) :
      Rd_entry_d x' y' j₁ := by
    obtain_dep ⟨z,xz,zy⟩ := (oldComp.2 x y).mp xy
    obtain_dep ⟨u,uB,x'u⟩ := elem.1.1.2.2 x' (bij.1.1.output_mem_of_pairMember xx)
    have zu := comm x x' z u xx xz x'u
    have uy := (fs u y).mpr ⟨uB,z,(e₀' u z).mpr zu,zy⟩
    exact (jc.2 x' y').mpr ⟨u,x'u,(ν's u y').mpr ⟨uB,y,uy,yy⟩⟩
  refine ⟨H',j₁,⟨q',D,u,A',U',a',G,p',B',T',j',ν',gen',power',tgt,⟨ν'e.1,surj⟩,ν'e,jc⟩,
    filterImg,fun x' y' => ⟨?_,?_⟩⟩
  · intro xy
    obtain_dep ⟨x,hx,xx⟩ := bij.2 x' (je.1.1.input_mem_of_pairMember xy)
    obtain_dep ⟨y,hy,xy₀⟩ := oldArrow.1.1.2.2 x hx
    obtain_dep ⟨z,_,yz⟩ := outBij.1.1.2.2 y hy
    exact ⟨x,y,xx,xy₀,je.1.1.1.2 x' z y' (square x x' y z xx xy₀ yz) xy ▸ yz⟩
  · rintro ⟨x,y,xx,xy,yy⟩
    exact square x x' y y' xx xy yy

end YesMetaZFC.SetTheory.Pmax
end _merged_0_RelationSuccessorCopy

section _merged_1_RelationHistoryNumericArrows
/-! # 同一原过渡图的实际同构换码 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) in
set_predicate Il_arrow_copy_d / il_arrow_copy_m (π f σ l) in M using hE :=
  ⟪(∀ p ∈ l, ∃ x y, kpair0_sat_l(p,x,y)) ∧
    ∀ u v, rd_entry0_sat_l(u,v,l) ↔ ∃ x y,
      rd_entry0_sat_l(x,u,π) ∧ rd_entry0_sat_l(x,y,f) ∧ rd_entry0_sat_l(y,v,σ)⟫

section
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 实际双射的逆图保持同样的全内部初等性，条目由原图反转得到。 -/
theorem il_recode_inverse_l {ω c X R d P S π : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d I c X R) (dst : Smdl_d I d P S)
    (bij : M.IsSetBijectionFromTo I π X P) (map : Smap_d I ω c d X P π) :
    ∃ u, Smap_d I ω d c P X u ∧ ∀ y x, Rd_entry_d y x u ↔ Rd_entry_d x y π := by
  obtain_dep ⟨u,ub,read⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
  exact ⟨u,smap_of_iso_l I Z hw dst src ub (fun x y p q xp yq =>
    (map.relation_l I Z hw src dst ((read x p).mp xp) ((read y q).mp yq)).symm),read⟩

/-- 换码后的过渡图由两端双射与原箭头的精确复合确定。 -/
theorem il_arrow_copy_l {ω c X R a Y d P S b Q π f σ : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d I c X R) (src' : Smdl_d I d P S)
    (pi : M.IsSetBijectionFromTo I π X P) (em : Smap_d I ω c d X P π)
    (map : Smap_d I ω c a X Y f) (out : Smap_d I ω a b Y Q σ) :
    ∃ l, Smap_d I ω d b P Q l ∧ Il_arrow_copy_d π f σ l := by
  obtain_dep ⟨u,ue,us⟩ := il_recode_inverse_l Z hw src src' pi em
  obtain_dep ⟨g,eg,gs⟩ := smap_comp_l I Z ue map
  obtain_dep ⟨l,el,ls⟩ := smap_comp_l I Z eg out
  refine ⟨l,el,el.1.1.1.1,fun x y => (ls x y).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,b,xb,by₀⟩
    obtain_dep ⟨_,a,xa,ab⟩ := (gs x b).mp xb
    exact ⟨a,b,(us x a).mp xa,ab,by₀⟩
  · rintro ⟨a,b,ax,ab,by₀⟩
    have xP := pi.1.1.output_mem_of_pairMember ax
    exact ⟨xP,b,(gs x b).mpr ⟨xP,a,(us x a).mpr ax,ab⟩,by₀⟩

end

variable (hE : Extensional M) in
private set_predicate Il_recode_edge_d / il_recode_edge_m (E G r l) in M using hE :=
  ⟪∃ i j f p q c d π σ, kpair0_sat_l(r,i,j) ∧ rd_entry0_sat_l(r,f,G) ∧
    rd_entry0_sat_l(i,p,E) ∧ rd_entry0_sat_l(j,q,E) ∧
    kpair0_sat_l(p,c,π) ∧ kpair0_sat_l(q,d,σ) ∧ Il_arrow_copy_d(π,f,σ,l)⟫

structure Il_recode_arrows_d (I : kpair_convention_l.Interpretation M) (T E G K : M.Domain) : Prop where
  function : M.IsSetFunction I K
  domain : M.IsDomainOf I T K
  read : ∀ i j f p q c d π σ l, It_map_d G i j f →
    Rd_entry_d i p E → Rd_entry_d j q E → KPair_d M p c π → KPair_d M q d σ →
    It_map_d K i j l → Il_arrow_copy_d π f σ l

variable (ZC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l ZC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))

/-- 沿原边集收集每个已换码的箭头，包含极限腿和根到各阶段的原箭头。 -/
theorem il_history_recode_arrows_l {ω α T Q G E N : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (rows : Il_recode_rows_d I ω α Q E N) : ∃ K, Il_recode_arrows_d I T E G K := by
  let ρ : Env M 2 := ⟨Fin.cases E (fun _ => G),fun _ => E⟩
  let φ : BinarySchema 2 := {code := closedₛ il_recode_edge_m (.bound 2) (.bound 3) (.bound 1) .newest}
  have spec r l : φ.denote ρ r l ↔ Il_recode_edge_d E G r l := readₛ il_recode_edge_sat_l Z.1 ..
  have total r (rT : M.mem r T) : ∃ l, φ.denote ρ r l := by
    obtain_dep ⟨i,j,ij⟩ := diag.order.relation r rT
    obtain ⟨iα,jα⟩ := diag.order.bound i j ⟨r,ij,rT⟩
    obtain_dep ⟨c,X,R,ic,src⟩ := diag.model_l Z iα
    obtain_dep ⟨a,Y,V,ja,tgt⟩ := diag.model_l Z jα
    obtain_dep ⟨p,ip⟩ := (rows.archive_domain i).mp iα
    obtain_dep ⟨q,jq⟩ := (rows.archive_domain j).mp jα
    obtain_dep ⟨d,P,S,π,pc,src',pi,em⟩ := rows.read i p c X R ip ic src
    obtain_dep ⟨b,Q',T',σ,qb,_,_,out⟩ := rows.read j q a Y V jq ja tgt
    obtain_dep ⟨f,rf⟩ := (diag.map_domain r).mp rT
    have map := diag.elementary i j f c X R a Y V ⟨r,ij,rf⟩ ic ja src tgt
    obtain_dep ⟨l,_,copy⟩ := il_arrow_copy_l Z hw src src' pi em map out
    exact ⟨l,(spec r l).mpr ⟨i,j,f,p,q,d,b,π,σ,ij,rf,ip,jq,pc,qb,copy⟩⟩
  obtain_dep ⟨W,collect⟩ := ZF.collection_exists_d Z φ ρ T total
  obtain_dep ⟨K,fn,read⟩ := ZFC.uniformize_formula_l I ZC φ ρ (X := T) (Y := W) collect
  refine ⟨K,fn.1,fn.2.1,fun i j f p q c d π σ l old ip jq pc qd new => ?_⟩
  obtain_dep ⟨r,pair,rf⟩ := old
  obtain_dep ⟨s,code,sl⟩ := new
  have sr := kpair_unique_l M Z.1 code pair
  subst s
  obtain_dep ⟨i',j',f',p',q',c',d',π',σ',pair',rf',ip',jq',pc',qd',test⟩ := (spec r l).mp (read r l sl)
  obtain_dep ⟨ei,ej⟩ := kpair_injective_l M pair' pair
  subst i' j'
  have ep := rows.archives.2 i p' p ip' ip
  have eq := rows.archives.2 j q' q jq' jq
  have ef := diag.map_function.2 r f' f rf' rf
  subst p' q' f'
  exact (kpair_injective_l M pc' pc).2 ▸ (kpair_injective_l M qd' qd).2 ▸ test

end YesMetaZFC.SetTheory.Pmax
end _merged_1_RelationHistoryNumericArrows
