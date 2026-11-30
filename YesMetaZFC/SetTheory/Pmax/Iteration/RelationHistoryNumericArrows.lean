import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryNumericRows
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationSuccessorCopy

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
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 实际双射的逆图保持同样的全内部初等性，条目由原图反转得到。 -/
theorem il_recode_inverse_l {ω c X R d P S π : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d I c X R) (dst : Smdl_d I d P S)
    (bij : M.IsSetBijectionFromTo I π X P) (map : Smap_d I ω c d X P π) :
    ∃ u, Smap_d I ω d c P X u ∧ ∀ y x, Rd_entry_d y x u ↔ Rd_entry_d x y π := by
  obtain ⟨u,ub,read⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
  exact ⟨u,smap_of_iso_l I Z hw dst src ub (fun x y p q xp yq =>
    (map.relation_l I Z hw src dst ((read x p).mp xp) ((read y q).mp yq)).symm),read⟩

/-- 换码后的过渡图由两端双射与原箭头的精确复合确定。 -/
theorem il_arrow_copy_l {ω c X R a Y d P S b Q π f σ : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d I c X R) (src' : Smdl_d I d P S)
    (pi : M.IsSetBijectionFromTo I π X P) (em : Smap_d I ω c d X P π)
    (map : Smap_d I ω c a X Y f) (out : Smap_d I ω a b Y Q σ) :
    ∃ l, Smap_d I ω d b P Q l ∧ Il_arrow_copy_d π f σ l := by
  obtain ⟨u,ue,us⟩ := il_recode_inverse_l Z hw src src' pi em
  obtain ⟨g,eg,gs⟩ := smap_comp_l I Z ue map
  obtain ⟨l,el,ls⟩ := smap_comp_l I Z eg out
  refine ⟨l,el,el.1.1.1.1,fun x y => (ls x y).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,b,xb,by₀⟩
    obtain ⟨_,a,xa,ab⟩ := (gs x b).mp xb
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
local notation "Z" => ZFC.models_zf_l ZC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))

/-- 沿原边集收集每个已换码的箭头，包含极限腿和根到各阶段的原箭头。 -/
theorem il_history_recode_arrows_l {ω α T Q G E N : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (rows : Il_recode_rows_d I ω α Q E N) : ∃ K, Il_recode_arrows_d I T E G K := by
  let ρ : Env M 2 := ⟨Fin.cases E (fun _ => G),fun _ => E⟩
  let φ : BinarySchema 2 := {code := closedₛ il_recode_edge_m (.bound 2) (.bound 3) (.bound 1) .newest}
  have spec r l : φ.denote ρ r l ↔ Il_recode_edge_d E G r l := readₛ il_recode_edge_sat_l Z.1 ..
  have total r (rT : M.mem r T) : ∃ l, φ.denote ρ r l := by
    obtain ⟨i,j,ij⟩ := diag.order.relation r rT
    obtain ⟨iα,jα⟩ := diag.order.bound i j ⟨r,ij,rT⟩
    obtain ⟨c,X,R,ic,src⟩ := diag.model_l Z iα
    obtain ⟨a,Y,V,ja,tgt⟩ := diag.model_l Z jα
    obtain ⟨p,ip⟩ := (rows.archive_domain i).mp iα
    obtain ⟨q,jq⟩ := (rows.archive_domain j).mp jα
    obtain ⟨d,P,S,π,pc,src',pi,em⟩ := rows.read i p c X R ip ic src
    obtain ⟨b,Q',T',σ,qb,_,_,out⟩ := rows.read j q a Y V jq ja tgt
    obtain ⟨f,rf⟩ := (diag.map_domain r).mp rT
    have map := diag.elementary i j f c X R a Y V ⟨r,ij,rf⟩ ic ja src tgt
    obtain ⟨l,_,copy⟩ := il_arrow_copy_l Z hw src src' pi em map out
    exact ⟨l,(spec r l).mpr ⟨i,j,f,p,q,d,b,π,σ,ij,rf,ip,jq,pc,qb,copy⟩⟩
  obtain ⟨W,collect⟩ := ZF.collection_exists_d Z φ ρ T total
  obtain ⟨K,fn,read⟩ := ZFC.uniformize_formula_l I ZC φ ρ (X := T) (Y := W) collect
  refine ⟨K,fn.1,fn.2.1,fun i j f p q c d π σ l old ip jq pc qd new => ?_⟩
  obtain ⟨r,pair,rf⟩ := old
  obtain ⟨s,code,sl⟩ := new
  have sr := kpair_unique_l M Z.1 code pair
  subst s
  obtain ⟨i',j',f',p',q',c',d',π',σ',pair',rf',ip',jq',pc',qd',test⟩ := (spec r l).mp (read r l sl)
  obtain ⟨ei,ej⟩ := kpair_injective_l M pair' pair
  subst i' j'
  have ep := rows.archives.2 i p' p ip' ip
  have eq := rows.archives.2 j q' q jq' jq
  have ef := diag.map_function.2 r f' f rf' rf
  subst p' q' f'
  exact (kpair_injective_l M pc' pc).2 ▸ (kpair_injective_l M qd' qd).2 ▸ test

end YesMetaZFC.SetTheory.Pmax
