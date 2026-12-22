import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstProgramName
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLevelNumber
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptableHeight
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportSections
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterProjectum
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterDiagonal

/-! # 非空宏后继一定向前驱高度投射

在后继里取从前驱高度到前驱的满射 g。含 g 以及全部输入的规范壳
既包含前驱的每个成员，又包含前驱本身。由带谓词的基本运算闭包，
这个壳等于后继。对其单值名字对角化，得到第一投射的上界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {Y : M.Domain}
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X A R)
local_alias "N₀" => smdl_structure_l I (R := R) hs.1.2.1
include hw oa lx hs

theoremₛ Ra_sw_closed_d.cuts_l (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X L)
    (h : Ra_sw_closed_d k ω A X L H) (uh : M.mem u H) : Ra_closed_d A H := by
  refine ⟨h.rud_l Z hw oa lx og ord hs uh,?_⟩
  intro x xh D cut
  have xx := h.1 _ xh
  have dx := (ja_value_closed_l K oa lx).2 x xx D cut
  let η : Env N₀ 1 := ⟨fun _ => ⟨x,xx⟩,fun _ => ⟨x,xx⟩⟩
  have read (y : N₀.Domain) :
      Formula.satisfies (η.push y) (pr_cut_m (.bound 1) .newest) ↔ Ra_cut_d A x y.val :=
    pr_cut_term_sat_l I k hs (ja_value_trans_l K lx) _ (.bound 1) .newest
  obtain_dep ⟨y,yh,yes⟩ := h.host_witness_l Z hw oa lx og ord hs (fun _ _ => Iff.rfl) uh
    (.bounded (.cut ..)) (pr_cut_closed_l _ _ rfl rfl) η (fun _ => xh) ⟨⟨D,dx⟩,(read _).mpr cut⟩
  exact ra_cut_unique_l Z.1 ((read y).mp yes) cut ▸ yh

theoremₛ Ra_sw_closed_d.range_l (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X L)
    (h : Ra_sw_closed_d k ω A X L H) (gh : M.mem g H) (sub : M.MemberSubset ρ H)
    (fn : M.IsSetFunctionFromTo I g ρ Y) (onto : M.IsSetSurjectiveOnto I g ρ Y) :
    M.MemberSubset Y H ∧ M.mem Y H := by
  have gx := h.1 _ gh
  have tr := ja_value_trans_l K lx
  constructor
  · intro y yy
    obtain_dep ⟨i,ir,iy⟩ := onto y yy
    have ih := sub _ ir
    have yx := (rd_entry_transitive_l tr gx iy).2
    let η : Env N₀ 2 := ⟨Fin.cases ⟨i,h.1 _ ih⟩ (fun _ => ⟨g,gx⟩),fun _ => ⟨g,gx⟩⟩
    let φ : Formula 1 3 := rd_entry0_m (.bound 1) .newest (.bound 2)
    have d : φ.IsDelta0 := rd_entry0_delta_l ..
    have cφ : φ.FreeClosed := rd_entry0_m_freeClosed _ _ _ rfl rfl rfl
    have read (x : N₀.Domain) :
        Formula.satisfies (η.push x) (pr_base_m φ) ↔ Rd_entry_d i x.val g :=
      (pr_base_sat_l I k hs tr _ _ d).trans (rd_entry0_sat_l Z.1 _ (.bound 1) .newest (.bound 2))
    obtain_dep ⟨z,zh,yes⟩ := h.host_witness_l Z hw oa lx og ord hs (fun _ _ => Iff.rfl) gh
      (.bounded (.pure d)) (pr_base_closed_l _ cφ) η (Fin.cases ih (fun _ => gh)) ⟨⟨y,yx⟩,(read _).mpr iy⟩
    exact fn.1.2 i z.val y ((read z).mp yes) iy ▸ zh
  · apply h.rud_l Z hw oa lx og ord hs gh .range g g g gh gh gh Y
    intro y
    exact ⟨fun yy => (onto y yy).imp fun _ q => q.2,fun ⟨i,iy⟩ => fn.output_mem_of_pairMember iy⟩

variable (ob : M.IsOrdinal β) (ly : Ja_value_d A β Y) (lim : M.IsLimitOrdinal ρ)
    (ht : Ra_height_d ρ Y) (step : Ja_step_d A Y X)
include ob ly lim ht step

theoremₛ ja_step_generated_l : ∃ g, M.mem g X ∧ M.IsSetFunctionFromTo I g ρ Y ∧
    M.IsSetSurjectiveOnto I g ρ Y ∧ Ra_r1_gen_d k ω c X ρ g := by
  have ⟨_,yx,yy⟩ := ja_step_spec_l K step
  have low : M.MemberSubset ρ Y := fun i ir => ((ht i).mp ir).1
  have sub : M.MemberSubset ρ X := fun i ir => yx _ (low _ ir)
  obtain_dep ⟨a,ar⟩ := lim.2.1
  obtain_dep ⟨t,tx,part⟩ := ja_ordinal_part_l Z oa lx yy
  have rx : M.mem ρ X := Z.1.eq_of_same_members t ρ (fun i => (part i).trans (ht i).symm) ▸ tx
  obtain_dep ⟨f,fx,inj⟩ := ja_level_number_l Z hw ob ly lim ht oa lx yy
  obtain_dep ⟨g,gx,fn,onto,_⟩ := ja_retract_l Z oa lx rx yy ⟨a,low _ ar⟩ fx inj
  obtain_dep ⟨T,γ,L,H,seed,og,ord,hull⟩ := ra_sw_projectum_hull_l Z oa hw lx sub gx
  have gh := hull.1 g ((seed g).mpr (.inr rfl))
  have rh : M.MemberSubset ρ H := fun i ir => hull.1 i ((seed i).mpr (.inl ir))
  have sh := hull.2.1
  obtain ⟨yh,inside⟩ := sh.range_l Z hw oa lx hs og ord gh rh fn onto
  have all := ja_step_le_l K yh inside (sh.cuts_l Z hw oa lx hs og ord gh) step
  exact ⟨g,gx,fn,onto,fun _ xx => hull.ordinal_def_l Z hw oa lx hs (fun _ _ => Iff.rfl)
    ob ly ht yx lim og ord seed (all _ xx)⟩

theoremₛ Ra_pr1_d.step_l (proj : Ra_pr1_d k ω c X σ) : M.MemberSubset σ ρ := by
  obtain_dep ⟨g,gx,_,_,gen⟩ := ja_step_generated_l Z hw oa lx hs ob ly lim ht step
  obtain_dep ⟨Q,tab⟩ := ra_mc_exists_l Z (c := c) (C := X) (ρ := ρ) (p := g) hw
  have low : M.MemberSubset ρ X := fun i ir => (ja_step_spec_l K step).2.1 _ ((ht i).mp ir).1
  have absent := tab.not_mem_of_generated_l Z hw oa lx hs lim low gx gen
  exact tab.projectum_le_l Z hw oa lx hs lim gx absent proj

end YesMetaZFC.SetTheory.InnerModel
