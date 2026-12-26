import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedFinite
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterSolidity
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageUnion

/-! # 有界初等图下的有限高参数与坚实性
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j i x y a b V n z h p u v β E B T : M.Domain}
variable {U W T' ρ ν θ h' p' K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (sx : Spred_d I c X B R) (sy : Spred_d I b Y U S)
    (tr : M.TransitiveSet X) (ty : M.TransitiveSet Y) (cx : Rd_closed_d X)
    (map : Spred_s0map_d I c R b S j sx.1 sy.1)
include Z hw sx sy tr ty cx map

/-- 投射取对象像或逐点像上确界时，高参数的每一位仍在新投射之上或等于新投射。 -/
theoremₛ Spred_s0map_d.param_l (ht : Ra_height_d θ X) (hv : Ra_height_d β Y)
    (hp : Rp_param_d k ω θ ρ p) (pp : Rd_entry_d p p' j)
    (cut : Rd_entry_d ρ ν j ∨ Ra_image_union_d j ρ ν ∨ ρ = θ) :
    Rp_param_d k ω β ν p' := by
  have low := cx.naturals_l Z hw (map.inject.1.input_mem_of_pairMember pp)
  haveₛ⟨fin,im⟩ := map.finite_image_l Z hw sx sy tr ty cx low pp hp.1
  have high u (hu : M.mem u p') : M.mem u β ∧ M.MemberSubset ν u := by
    haveₛ⟨i,ip,iu⟩ := (im _).mp hu
    have oi := ((ht i).mp (hp.2.1 _ ip)).2
    have ou := (map.ordinal_l k sx sy tr ty iu).mp oi
    refine ⟨(hv _).mpr ⟨map.inject.1.output_mem_of_pairMember iu,ou⟩,?_⟩
    have sub := hp.2.2 _ ip
    rcases cut with rv | img | eq
    · exact (map.subset_l I k sx sy tr ty rv iu).mp sub
    · intro z zv
      haveₛ⟨a,ar,y,ay,zy⟩ := (img _).mp zv
      exact ou.transitive _ ((map.mem_l k sx sy ay iu).mp (sub _ ar)) _ zy
    exact (KP.mem_irrefl_d k i (sub _ (eq.symm ▸ hp.2.1 _ ip))).elim
  exact ⟨fin,fun i h => (high i h).1,fun i h => (high i h).2⟩

/-- 有限参数的高尾按位取像。对每个旧位置，只调用该处整表的运送定理。
同一论证适用于本级整表直接取像及高一行小表的截取。 -/
theoremₛ Spred_s0map_d.solid_of_data_l (fin : Finite_d I ω p)
    (solid : Rp_solid_d C p h) (pp : Rd_entry_d p p' j)
    (lift : ∀ {i y W V}, M.mem i p → Rd_entry_d i y j → Rd_entry_d W V j →
      Rp_data_d C i W h → Rp_data_d E y V h') :
    Rp_solid_d E p' h' := by
  have fn := map.inject.1
  have px := fn.input_mem_of_pairMember pp
  have nt := cx.naturals_l Z hw px
  have im := (map.finite_image_l Z hw sx sy tr ty cx nt pp fin).2
  intro y yp
  haveₛ⟨i,ip,iy⟩ := (im _).mp yp
  haveₛ⟨W,tail,data⟩ := solid _ ip
  have fw := ZF.finite_subset_l I Z fin (show M.MemberSubset W p from fun _ h => ((tail _).mp h).1)
  have wx := rd_finite_mem_l Z hw cx px fw fun _ h => tr _ px _ ((tail _).mp h).1
  chaseₛ [fn] at W as ⟨V,_,wv⟩
  have part := (map.finite_image_l Z hw sx sy tr ty cx nt wv fw).2
  refine ⟨V,?_,lift ip iy wv data⟩
  intro z
  rw [part,im]
  constructor
  · rintro ⟨x,xw,xz⟩
    haveₛ⟨xp,ix⟩ := (tail x).mp xw
    exact ⟨⟨x,xp,xz⟩,(map.mem_l k sx sy iy xz).mp ix⟩
  rintro ⟨⟨x,xp,xz⟩,yz⟩
  exact ⟨x,(tail _).mpr ⟨xp,(map.mem_l k sx sy iy xz).mpr yz⟩,xz⟩

/-- 已有整张理论正向传递时，参数各高位的见证也传递。
在这里使用表自身的界，不要求这个界低于投射。 -/
theoremₛ Spred_s0map_d.solid_l (ot : M.IsOrdinal θ) (lev : Rth_level_d k ω c X θ n C ρ)
    (fin : Finite_d I ω p) (solid : Rp_solid_d C p h) (pp : Rd_entry_d p p' j)
    (hh : Rd_entry_d h h' j)
    (lift : ∀ ⦃i y u v T T'⦄, M.mem i θ → Rd_entry_d i y j → Rd_entry_d u v j →
      Rd_entry_d T T' j → Rth_at_d C i u T → Rth_at_d E y v T') : Rp_solid_d E p' h' := by
  refine map.solid_of_data_l Z hw sx sy tr ty cx fin solid pp ?_
  rintro i y W V _ iy wv ⟨u,T,key,hit⟩
  haveₛ⟨it,ux,tx,_⟩ := (lev.entry_l Z hw ot).mp hit
  chaseₛ [map.inject] at u as ⟨v,_,uv⟩
  chaseₛ [map.inject] at T as ⟨T',_,tt⟩
  exact ⟨v,T',(map.kpair_l k sx sy tr ty wv hh uv).mp key,lift it iy uv tt hit⟩

end YesMetaZFC.SetTheory.InnerModel
