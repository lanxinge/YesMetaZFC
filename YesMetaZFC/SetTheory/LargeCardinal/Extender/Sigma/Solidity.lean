import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.UpperBlock
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterSolidity
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedFinite

/-! # 有限高参数与坚实性见证的像
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d P i x y a b V n z h H F p u v : M.Domain}
variable {β m E B J L Q T U W G T' ρ ν θ h' p' K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {kind : Ru_kind M}
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j kind)
include Z act

/-- 投射取对象像或逐点像上确界时，高参数的每一位仍在新投射之上或等于新投射。 -/
theoremₛ Eu_action_d.param_l (ht : Ra_height_d θ X) (hv : Ra_height_d β Y)
    (hp : Rp_param_d k ω θ ρ p) (pp : Rd_entry_d p p' j)
    (cut : Rd_entry_d ρ ν j ∨ Ra_image_union_d j ρ ν ∨ ρ = θ) :
    Rp_param_d k ω β ν p' := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨_,_,_,lx,_⟩ := uq.order
  have tr := ja_value_trans_l K lx
  have cx := uq.source.amenable.1
  have m := act.elementary.s0_l I
  have low := cx.naturals_l Z hw (m.inject.1.input_mem_of_pairMember pp)
  haveₛ⟨fin,im⟩ := m.finite_image_l Z hw uq.source.model uq.target tr uq.collapse.transitive cx low pp hp.1
  have high u (hu : M.mem u p') : M.mem u β ∧ M.MemberSubset ν u := by
    haveₛ⟨i,ip,iu⟩ := (im _).mp hu
    have oi := ((ht i).mp (hp.2.1 _ ip)).2
    have ou := (m.ordinal_l k uq.source.model uq.target tr uq.collapse.transitive iu).mp oi
    refine ⟨(hv _).mpr ⟨m.inject.1.output_mem_of_pairMember iu,ou⟩,?_⟩
    have sub := hp.2.2 _ ip
    rcases cut with rv | img | eq
    · have map := act.bounded_l Z
      transferₛ from sub via map.delta using [rv,iu] reading Formula.satisfies_subset_iff
    · intro z zv
      haveₛ⟨a,ar,y,ay,zy⟩ := (img _).mp zv
      exact ou.transitive _ ((m.mem_l k uq.source.model uq.target ay iu).mp (sub _ ar)) _ zy
    exact (KP.mem_irrefl_d k i (sub _ (eq.symm ▸ hp.2.1 _ ip))).elim
  exact ⟨fin,fun i h => (high i h).1,fun i h => (high i h).2⟩

/-- 有限参数的高尾按位取像。对每个旧位置，只调用该处整表的运送定理。
同一论证适用于本级整表直接取像及高一行小表的截取。 -/
theoremₛ Eu_action_d.solid_of_data_l (fin : Finite_d I ω p)
    (solid : Rp_solid_d C p h) (pp : Rd_entry_d p p' j)
    (lift : ∀ {i y W V}, M.mem i p → Rd_entry_d i y j → Rd_entry_d W V j →
      Rp_data_d C i W h → Rp_data_d E y V h') :
    Rp_solid_d E p' h' := by
  have uq := act.quot
  have hw := uq.source.omega
  haveₛ⟨_,_,_,lx,_⟩ := uq.order
  have tr := ja_value_trans_l K lx
  have cx := uq.source.amenable.1
  have m := act.elementary.s0_l I
  have fn := m.inject.1
  have px := fn.input_mem_of_pairMember pp
  have nt := cx.naturals_l Z hw px
  have im := (m.finite_image_l Z hw uq.source.model uq.target tr uq.collapse.transitive cx nt pp fin).2
  intro y yp
  haveₛ⟨i,ip,iy⟩ := (im _).mp yp
  haveₛ⟨W,tail,data⟩ := solid _ ip
  have fw := ZF.finite_subset_l I Z fin (show M.MemberSubset W p from fun _ h => ((tail _).mp h).1)
  have wx := rd_finite_mem_l Z hw cx px fw fun _ h => tr _ px _ ((tail _).mp h).1
  haveₛ⟨V,_,wv⟩ := fn.2.2 _ wx
  have part := (m.finite_image_l Z hw uq.source.model uq.target tr uq.collapse.transitive cx nt wv fw).2
  refine ⟨V,?_,lift ip iy wv data⟩
  intro z
  rw [part,im]
  constructor
  · rintro ⟨x,xw,xz⟩
    haveₛ⟨xp,ix⟩ := (tail x).mp xw
    exact ⟨⟨x,xp,xz⟩,(m.mem_l k uq.source.model uq.target iy xz).mp ix⟩
  rintro ⟨⟨x,xp,xz⟩,yz⟩
  exact ⟨x,(tail _).mpr ⟨xp,(m.mem_l k uq.source.model uq.target iy xz).mpr yz⟩,xz⟩

/-- 高位见证不要求其界低于投射。先搬运有限尾参数的全部成员，
再将该位的实际整表连同低级常量包一起送出。 -/
theoremₛ Eu_action_d.solid_l (ht : Ra_height_d θ X) (lev : Rth_level_d k ω c X θ n C ρ)
    (keep : Eu_preserve_d ω d L F J C θ E) (fin : Finite_d I ω p)
    (solid : Rp_solid_d C p h) (pp : Rd_entry_d p p' j) (hh : Rd_entry_d h h' j) :
    Rp_solid_d E p' h' := by
  have map := act.bounded_l Z
  haveₛ⟨_,_,oa,lx,_⟩ := act.quot.order
  have ot := (ht.nonempty_limit_l Z oa lx (map.inject.1.input_mem_of_pairMember pp)).1
  refine act.solid_of_data_l Z fin solid pp ?_
  rintro i y W V _ iy wv ⟨u,T,key,hit⟩
  haveₛ⟨it,ux,tx,_⟩ := (lev.entry_l Z act.quot.source.omega ot).mp hit
  haveₛ⟨v,_,uv⟩ := map.inject.1.2.2 _ ux
  haveₛ⟨T',_,tt⟩ := map.inject.1.2.2 _ tx
  refine ⟨v,T',?_,act.table_image_l Z keep it iy uv tt hit⟩
  transferₛ from key via map.delta using [uv,wv,hh,kpair0_delta_l] reading kpair0_sat_l

end YesMetaZFC.SetTheory.LargeCardinal
