import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseCatalog
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseReserve
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistorySize

/-! # 在第一条链预留所有可数序型列

每个目标三元组决定首只短鼠、一次有限移动和其后第 ω 站。
同一站的每个内部参数至多给出一条所需的列。按站的大小同时保留这些列，
故所用总基数仍不超过当前前缀的无限界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ P B j τ T ν η b A J N p q f g W : M.Domain}

section
variable (k : M.Models KP)

set_predicate Dj_projected_site_d / dj_projected_site_m (ω τ T ν j η b A J N) in M using k,k.1 :=
  ⟪∃ S s, ∃ n ∈ ω, ∃ d X U, rd_entry0_sat_l(η,τ,j) ∧ rd_entry0_sat_l(S,T,j) ∧
    rd_entry0_sat_l(n,ν,j) ∧ Dj_first_d(ω,η,S,s) ∧ Dj_mouse_at_d(s,n,d,X,U) ∧
    Dj_omega_column_d(ω,d,X,U,b,A,J,N)⟫

set_predicate Dj_projected_at_d / dj_projected_at_m (f p ω τ T ν j) in M using k,k.1 :=
  ⟪Fn0_d(ω,τ,f) ∧ ∃ η b A J N, Dj_projected_site_d(ω,τ,T,ν,j,η,b,A,J,N) ∧ p ∈ A ∧
    ∃ C, Dj_catalog_d(ω,b,A,J,N,p,C) ∧ ∀ i ∈ ω, ∃ z, ∃ x ∈ η, ∃ y ∈ τ, ∃ E,
      rd_entry0_sat_l(i,z,N) ∧ Dj_trace_enum_d(z,C,x,E) ∧ rd_entry0_sat_l(x,y,j) ∧ rd_entry0_sat_l(i,y,f)⟫

set_predicate Dj_projected_line_d / dj_projected_line_m (ω τ T ν j f) in M using k :=
  ⟪∃ p, Dj_projected_at_d(f,p,ω,τ,T,ν,j)⟫
end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
include hw

theoremₛ Dj_iterate_d.small_l {d X U i} (inf : M.IsInfiniteCardinal I ω μ)
    (size : M.CardinalLessOrEqual I X μ) (iw : M.mem i ω ∨ i = ω)
    (run : Dj_iterate_d k d X U i b A J) : M.CardinalLessOrEqual I A μ := by
  obtain_dep ⟨δ,hd⟩ := ZF.exists_hartogsNumber Z I μ
  have reg := ZFC.hartogs_regular_l I C hw inf hd
  have md := (hd.2 μ inf.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  have id' := iw.elim (hd.1.transitive ω wd i) (fun eq => eq.symm ▸ wd)
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,p,si⟩ := run
  obtain_dep ⟨a,ad,u,au⟩ := ((dj_history0_iff_l k).mp p).small_stage_l C hw wd reg md size id' si
  obtain_dep ⟨_,am⟩ := (hd.2 a (hd.1.mem ad)).mp ad
  exact ZF.exists_compositionInjection Z I au am

variable (inv : Lr_inverse_d k P B j)
include inv

theoremₛ Dj_projected_site_d.unique_l {η' b' A' J' N'} (s : Dj_projected_site_d k ω τ T ν j η b A J N)
    (s' : Dj_projected_site_d k ω τ T ν j η' b' A' J' N') :
    η = η' ∧ b = b' ∧ A = A' ∧ J = J' ∧ N = N' := by
  obtain_dep ⟨_,_,_,_,_,_,_,et,st,nv,first,move,col⟩ := s
  obtain_dep ⟨_,_,_,_,_,_,_,et',st',nv',first',move',col'⟩ := s'
  obtain rfl := inv.2.1.2 _ _ _ et et'
  obtain rfl := inv.2.1.2 _ _ _ st st'
  obtain rfl := inv.2.1.2 _ _ _ nv nv'
  obtain rfl := first.unique_l C hw first'
  obtain ⟨rfl,rfl,rfl⟩ := move.unique_l Z move'
  exact ⟨rfl,col.unique_l Z col'⟩

theoremₛ Dj_projected_site_d.size_l (inf : M.IsInfiniteCardinal I ω μ)
    (small : M.CardinalLessOrEqual I P μ) (s : Dj_projected_site_d k ω τ T ν j η b A J N) :
    M.CardinalLessOrEqual I A μ := by
  obtain_dep ⟨_,_,_,nw,_,_,_,et,_,_,first,⟨_,_,_,tag,run⟩,col⟩ := s
  obtain_dep ⟨_,_,_,_,ρ,_,code,_,re,_,gen⟩ := first.1
  obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l code
  have eb := inv.2.1.1.input_mem_of_pairMember et
  have rb := inv.1 η eb ρ re
  obtainₛ _,inc := ⟪ρ ↪ B⟫ using I via inv.1 ρ rb
  obtain_dep ⟨_,pm⟩ := small
  obtain_dep ⟨_,rp⟩ := ZF.exists_compositionInjection Z I inc inv.2.1
  have size := gen.2.2.2.bound_l C hw inf (ZF.exists_compositionInjection Z I rp pm)
  exact col.1.small_l C hw inf (run.small_l C hw inf size (.inl nw)) (.inr rfl)

theoremₛ Dj_projected_at_d.unique_l (h : Dj_projected_at_d k f p ω τ T ν j)
    (u : Dj_projected_at_d k g p ω τ T ν j) : f = g := by
  obtain_dep ⟨fn,η,b,A,J,N,site,_,D,catalog,read⟩ := h
  obtain_dep ⟨gn,_,_,_,_,_,site',_,_,other,read'⟩ := u
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := site.unique_l C hw inv site'
  obtain rfl := catalog.unique_l Z other
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,col⟩ := site
  apply fn.ext_l Z.1 gn
  intro i iw
  obtain_dep ⟨z,x,_,y,_,_,iz,enum,xy,iy⟩ := read i iw
  obtain_dep ⟨w,a,_,v,_,_,iw',enum',av,iv⟩ := read' i iw
  obtain rfl := (fn0_function_l k col.2.1).1.2 i z w iz iw'
  obtain rfl := enum.unique_l Z enum'
  exact ⟨y,iy,inv.2.1.1.1.2 _ _ _ av xy ▸ iv⟩

theoremₛ dj_projected_reserve_l (inf : M.IsInfiniteCardinal I ω μ)
    (small : M.CardinalLessOrEqual I P μ) (lines : ∀ ⦃f⦄, Fn0_d ω τ f → M.mem f W)
    (T ν : M.Domain) :
    ∃ O, (∀ f, M.mem f O ↔ Dj_projected_line_d k ω τ T ν j f) ∧
      M.MemberSubset O W ∧ M.CardinalLessOrEqual I O μ := by
  obtainₛ O,cut := ⟪f ∈ W | Dj_projected_line_d(ω,τ,T,ν,j,f)⟫
  have read f : M.mem f O ↔ Dj_projected_line_d k ω τ T ν j f :=
    (cut f).trans ⟨And.right,fun v => ⟨lines v.choose_spec.1,v⟩⟩
  refine ⟨O,read,fun _ h => ((cut _).mp h).1,?_⟩
  by_cases ne : ∃ f, M.mem f O
  case neg => exact ZF.exists_inclusionInjection Z I (fun x h => (ne ⟨x,h⟩).elim)
  obtain_dep ⟨f,fo⟩ := ne
  obtain_dep ⟨_,_,_,_,A,_,_,site,_⟩ := (read f).mp fo
  let φ : BinarySchema 5 := ⟨closedₛ dj_projected_at_m (.bound 1) .newest (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)⟩
  let ρ : Env M 5 := ⟨fun i => [ω,τ,T,ν,j].get i,fun _ => f⟩
  have sat x p : φ.denote ρ x p ↔ Dj_projected_at_d k x p ω τ T ν j := readₛ dj_projected_at_sat_l k ..
  obtain_dep ⟨G,fn,choose⟩ := ZFC.uniformize_formula_l I C φ ρ (X := O) (Y := A) (by
    intro g go
    obtain_dep ⟨p,h⟩ := (read g).mp go
    obtain_dep ⟨_,_,_,_,_,_,site',pa,_⟩ := (show Dj_projected_at_d k g p ω τ T ν j from h)
    exact ⟨p,(site'.unique_l C hw inv site).2.2.1 ▸ pa,(sat _ _).mpr h⟩)
  have inj : M.IsSetInjectionFromTo I G O A :=
    ⟨fn,fun x y p xp yp => ((sat _ _).mp (choose _ _ xp)).unique_l C hw inv ((sat _ _).mp (choose _ _ yp))⟩
  obtain_dep ⟨_,am⟩ := site.size_l C hw inv inf small
  exact ZF.exists_compositionInjection Z I inj am

end YesMetaZFC.SetTheory.InnerModel
