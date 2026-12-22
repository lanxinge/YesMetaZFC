import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTermBuild
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProofCodeNameBuild
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Finite

/-! # 在宏后继中给整层编号

在旧层 X 内，任一元素都有一份有限序数参数的名字。把这份参数集本身
看成从序数叶构造的项，用后继层中给出的配对图，把整棵项编进旧高度 θ。
项的核验表、名字的求值见证都在 X 中，只须在后继层中作一次有界选择。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h i x y : M.Domain}

variable (l : M.Models KP) in
private set_predicate Ra_level_name_d / ra_level_name_m (θ V Q h X i x) in M using l,l.1 :=
  ⟪∃ p ∈ X, ∃ T ∈ X, ∃ W ∈ X, Ra_term_d(θ,h,X,Q,h,X,i,p) ∧ Ra_si_name_d(V,T,W,p,x)⟫

variable (hw : M.IsOmega ω)
include hw

private theoremₛ Ra_level_name_d.unique_l (pair : Ra_pairing_d k θ Q h)
    (s : Ra_level_name_d θ V Q h X i x) (t : Ra_level_name_d θ V Q h X i y) : x = y := by
  obtain_dep ⟨p,_,_,_,_,_,sp,n⟩ := s
  obtain_dep ⟨q,_,_,_,_,_,tq,m⟩ := t
  obtain rfl := sp.unique_l Z pair pair.inj.1.1 tq
  exact ra_si_name_unique_l Z hw n m

/-- 不要求 θ 是基数，也不要求 θ 本身在 X 内。 -/
theoremₛ ja_level_number_l (oa : M.IsOrdinal a) (lx : Ja_value_d A a X)
    (lim : M.IsLimitOrdinal θ) (ht : Ra_height_d θ X) (ob : M.IsOrdinal b)
    (ly : Ja_value_d A b Y) (xy : M.mem X Y) :
    ∃ f, M.mem f Y ∧ M.IsSetInjectionFromTo I f X θ := by
  have tr := ja_value_trans_l K lx
  have cl := (ja_value_closed_l K oa lx).1
  have tx : M.MemberSubset θ X := fun i it => ((ht i).mp it).1
  obtain_dep ⟨δ,dy,ord⟩ := ja_ordinal_part_l Z ob ly xy
  have eq := Z.1.eq_of_same_members δ θ (fun z => (ord z).trans (ht z).symm)
  subst δ
  obtain_dep ⟨Q,h,qy,hy,sq,inj⟩ := ja_square_into_l Z hw ob ly lim dy
  have pair : Ra_pairing_d k θ Q h := ⟨sq,inj⟩
  obtain_dep ⟨V,cut⟩ := ra_cut_exists_l k A X
  have vy := (ja_value_closed_l K ob ly).2 X xy V cut
  obtain_dep ⟨S,read,rud,_,start⟩ := ra_term_set_l Z hw (hw.subset_limitOrdinal k lim) tx cl pair tr h X
  have ts : M.MemberSubset θ S := fun i it => start (tx i it) (.inl it)
  obtain_dep ⟨e,et⟩ := lim.2.1
  have name x (xx : M.mem x X) : ∃ i, M.mem i θ ∧ Ra_level_name_d θ V Q h X i x := by
    obtain_dep ⟨p,px,fin,po,T,tX,W,wX,n⟩ := ra_si_name_cover_l Z hw oa lx xx
    have ps := rd_finite_mem_l Z hw rud (ts e et) fin (fun i ip =>
      ts i ((ht i).mpr ⟨tr p px i ip,po i ip⟩))
    obtain_dep ⟨i,term⟩ := ((read p).mp ps).2
    have copy := n.congr_l Z (B := V) fun u ut =>
      (((ra_cut_iff_l.mp cut) u).trans (and_iff_right (tr T tX u ut))).symm
    exact ⟨i,term.1,p,px,T,tX,W,wX,term,copy⟩
  let φ : Delta0BinarySchema 5 := {
    code := closedₛ ra_level_name_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
      (.bound 1) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _
      (.conj (ra_term_delta_l ..) (ra_si_name_delta_l ..)))) }
  let ρ : Env M 5 := ⟨fun j => [θ,V,Q,h,X].get j,fun _ => X⟩
  have sat i x : φ.toBinarySchema.denote ρ i x ↔ Ra_level_name_d θ V Q h X i x :=
    readₛ ra_level_name_sat_l k ..
  obtain_dep ⟨f,fy,fn,choose⟩ := ja_uniform_l Z ob ly xy dy φ ρ
    (Fin.cases dy (Fin.cases vy (Fin.cases qy (Fin.cases hy (Fin.cases xy (fun j => j.elim0))))))
    (fun x xx => (name x xx).imp fun i a => ⟨a.1,(sat i x).mpr a.2⟩)
  exact ⟨f,fy,fn0_function_l k fn,fun x y i xi yi =>
    ((sat i x).mp (choose x i xi)).unique_l Z hw pair ((sat i y).mp (choose y i yi))⟩

end YesMetaZFC.SetTheory.InnerModel
