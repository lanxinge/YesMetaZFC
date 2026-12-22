import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptableHeight

/-! # 首次坍缩之前的首个新子集

只要后层已有 κ 到旧层高度的满射，后层就有一份旧层遗漏的 κ 子集。
在全部这样的子集中取首次出现的宏后继，在其前驱上逐个读回所有 κ 子集。
这两步都不需要可接受性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}

private set_predicate Ra_diagonal_d / ra_diagonal_m (X f i) in M :=
  ⟪∃ x ∈ X, rd_entry0_sat_l(x,i,f) ∧ i ∉ x⟫

/-- 层内对角化，不用在该层形成整个幂集。 -/
theoremₛ ja_diagonal_l (ob : M.IsOrdinal b) (ly : Ja_value_d A b Y)
    (xy : M.mem X Y) (ky : M.mem κ Y) (fy : M.mem f Y) (inj : M.IsSetInjectionFromTo I f X κ) :
    ∃ C, M.mem C Y ∧ M.MemberSubset C κ ∧ ¬ M.mem C X := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ ra_diagonal_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (.neg (.mem ..))) }
  let ρ : Env M 2 := ⟨Fin.cases X (fun _ => f),fun _ => X⟩
  have sat i : φ.denote ρ i ↔ Ra_diagonal_d X f i := readₛ ra_diagonal_sat_l Z.1 ..
  obtain_dep ⟨C,cy,read⟩ := ja_separation_l Z ob ly ky φ ρ (Fin.cases xy (fun _ => fy))
  refine ⟨C,cy,fun i h => ((read i).mp h).1,?_⟩
  intro cx
  obtain_dep ⟨i,ik,ci⟩ := inj.1.2.2 C cx
  have no (ic : M.mem i C) : False := by
    obtain_dep ⟨x,_,xi,nx⟩ := (sat i).mp ((read i).mp ic).2
    exact nx (inj.2 C x i ci xi ▸ ic)
  exact no ((read i).mpr ⟨ik,(sat i).mpr ⟨C,cx,ci,no⟩⟩)

/-- 高度被坍缩时，旧层没有收齐当前层的 κ 子集。 -/
theoremₛ ja_collapse_fresh_l (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (lx : Ja_value_d A a X)
    (lim : M.IsLimitOrdinal θ) (ht : Ra_height_d θ X) (ob : M.IsOrdinal b)
    (ly : Ja_value_d A b Y) (xy : M.mem X Y) (ky : M.mem κ Y)
    (fy : M.mem f Y) (fn : M.IsSetFunctionFromTo I f κ θ) (onto : M.IsSetSurjectiveOnto I f κ θ) :
    ∃ C, M.mem C Y ∧ M.MemberSubset C κ ∧ ¬ M.mem C X := by
  balance [ja_diagonal_l] via [(ja_level_onto_iff_l Z hw oa lx lim ht ob ly xy ky).mp ⟨f,fy,fn,onto⟩]

variable (l : M.Models KP) in
private set_predicate Ra_power_change_d / ra_power_change_m (A X κ c) in M using l :=
  ⟪∃ U W, Ja_value_d(A,c,U) ∧ ja_step_sat_l(A,U,W) ∧ ∃ D ∈ W, D ⊆ κ ∧ D ∉ X⟫

/-- 截到 c 为止，κ 的子集仍与旧层相同。 -/
structure Ra_power_cut_d (A a X κ c U : M.Domain) : Prop where
  ordinal : M.IsOrdinal c
  above : M.MemberSubset a c
  level : Ja_value_d A c U
  old : ∀ D, M.mem D U → M.MemberSubset D κ → M.mem D X

structure Ra_first_power_d (A a X κ c U W : M.Domain) : Prop extends Ra_power_cut_d A a X κ c U where
  step : Ja_step_d A U W
  fresh : ∃ D, M.mem D W ∧ M.MemberSubset D κ ∧ ¬ M.mem D U

include Z in
theoremₛ ra_first_power_l (oa : M.IsOrdinal a) (lx : Ja_value_d A a X)
    (ob : M.IsOrdinal b) (ly : Ja_value_d A b Y)
    (cy : M.mem C Y) (sub : M.MemberSubset C κ) (out : ¬ M.mem C X) :
    ∃ c U W, M.mem c b ∧ Ra_first_power_d A a X κ c U W := by
  obtainₛ S,read := ⟪c ∈ b | Ra_power_change_d(A,X,κ,c)⟫
  obtain_dep ⟨d,db,T,lt,V,step,cv⟩ := (ja_value_equation_l K ly C).mp cy
  obtain_dep ⟨c,cs,least⟩ := KP.mem_minimal_exists_d k
    ⟨d,(read d).mpr ⟨db,T,V,lt,step,C,cv,sub,out⟩⟩
  obtain_dep ⟨cb,U,W,lc,sw,D,dw,dk,miss⟩ := (read c).mp cs
  have oc := ob.mem cb
  have ac : M.MemberSubset a c := by
    rcases KP.ordinal_trichotomy_l k oa oc with eq | h | h
    · exact eq ▸ fun _ h => h
    · exact oc.transitive a h
    · exact (miss ((ja_value_equation_l K lx D).mpr ⟨c,h,U,lc,W,sw,dw⟩)).elim
  have old E (eu : M.mem E U) (ek : M.MemberSubset E κ) : M.mem E X := by
    apply Classical.byContradiction
    intro bad
    obtain_dep ⟨r,rc,P,lp,Q,sq,eq⟩ := (ja_value_equation_l K lc E).mp eu
    exact least r ((read r).mpr ⟨ob.transitive c cb r rc,P,Q,lp,sq,E,eq,ek,bad⟩) rc
  exact ⟨c,U,W,cb,⟨oc,ac,lc,old⟩,sw,D,dw,dk,fun du => miss (old D du dk)⟩

include Z in
theoremₛ Ra_first_power_d.unique_l (lx : Ja_value_d A a X) (p : Ra_first_power_d A a X κ c U W)
    (q : Ra_first_power_d A a X κ b V Y) : c = b ∧ U = V ∧ W = Y := by
  have no {i j B C D E} (s : Ra_first_power_d A a X κ i B C)
      (t : Ra_first_power_d A a X κ j D E) (ij : M.mem i j) : False := by
    obtain_dep ⟨u,uc,uk,miss⟩ := s.fresh
    have ud := (ja_value_equation_l K t.level u).mpr ⟨i,ij,B,s.level,C,s.step,uc⟩
    exact miss (ja_value_mono_l K s.above lx s.level u (t.old u ud uk))
  rcases KP.ordinal_trichotomy_l k p.ordinal q.ordinal with eq | lt | gt
  · subst b
    obtain rfl := ja_value_unique_l K p.level q.level
    exact ⟨rfl,rfl,ja_step_unique_l K p.step q.step⟩
  · exact (no p q lt).elim
  · exact (no q p gt).elim

section
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (lx : Ja_value_d A a X)
    (lim : M.IsLimitOrdinal θ) (ht : Ra_height_d θ X) (kt : M.mem κ θ)
include Z hw oa lx lim ht kt

/-- 从任一已坍缩层往下取首个增加 κ 子集的宏后继。 -/
theoremₛ ja_first_collapse_l (ob : M.IsOrdinal b) (ly : Ja_value_d A b Y)
    (ab : M.mem a b) (fy : M.mem f Y) (fn : M.IsSetFunctionFromTo I f κ θ)
    (onto : M.IsSetSurjectiveOnto I f κ θ) : ∃ c U W, M.mem c b ∧ Ra_first_power_d A a X κ c U W := by
  have xy := ja_value_mem_l K ab lx ly
  have ky := ja_value_trans_l K ly X xy κ ((ht κ).mp kt).1
  balance [ra_first_power_l] via [ja_collapse_fresh_l Z hw oa lx lim ht ob ly xy ky fy fn onto]

/-- 首个变化的前驱中没有到旧高度的满射。两层相同时只须取值域。 -/
theoremₛ Ra_power_cut_d.no_collapse_l (s : Ra_power_cut_d A a X κ c U)
    (fu : M.mem f U) (fn : M.IsSetFunctionFromTo I f κ θ) (onto : M.IsSetSurjectiveOnto I f κ θ) :
    False := by
  have ku := ja_value_mono_l K s.above lx s.level κ ((ht κ).mp kt).1
  have no (xu : M.mem X U) : False := by
    obtain_dep ⟨D,du,dk,miss⟩ := ja_collapse_fresh_l Z hw oa lx lim ht s.ordinal s.level xu ku fu fn onto
    exact miss (s.old D du dk)
  rcases KP.ordinal_trichotomy_l k oa s.ordinal with eq | ac | ca
  · subst c
    obtain rfl := ja_value_unique_l K lx s.level
    obtain_dep ⟨D,dx,ran⟩ := (ja_value_closed_l K oa lx).1.exists_l k .range fu fu fu
    have same : D = θ := Z.1.eq_of_same_members D θ fun y =>
      (ran y).trans ⟨fun ⟨_,iy⟩ => fn.output_mem_of_pairMember iy,
        fun yt => (onto y yt).imp fun _ h => h.2⟩
    exact KP.mem_irrefl_d k θ ((ht θ).mpr ⟨same ▸ dx,lim.1⟩)
  · exact no (ja_value_mem_l K ac lx s.level)
  · exact KP.mem_irrefl_d k c (s.above c ca)

end

end YesMetaZFC.SetTheory.InnerModel
