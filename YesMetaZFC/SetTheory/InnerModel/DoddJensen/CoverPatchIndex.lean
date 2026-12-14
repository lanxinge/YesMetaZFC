import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPatchGap

/-! # 把遗漏合成压到临界点

先从旧域 D 上的新矩阵排除 W 上的前驱解释，再将
D↪κ 与 D↠W 合成为 H 中的真实满射 κ↠W。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {κ H D W e f A B : M.Domain}
  {P : M.Domain → M.Domain → Prop} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
include Z

theoremₛ Dj_read_square_d.unique_l (fn : Fn0_d D W f)
    (left : Dj_read_square_d D f A P) (right : Dj_read_square_d D f B P) :
    A = B := by
  have ff := fn0_function_l k fn
  have dir {A B} (s : Dj_read_square_d D f A P) (t : Dj_read_square_d D f B P) :
      M.MemberSubset A B := by
    intro p pa
    obtain_dep ⟨i,id,j,jd,tag⟩ := s.1 p pa
    obtain_dep ⟨u,_,iu⟩ := ff.2.2 i id
    obtain_dep ⟨v,_,jv⟩ := ff.2.2 j jd
    obtain_dep ⟨q,pair,qb⟩ := (t.2 i j u v iu jv).mpr
      ((s.2 i j u v iu jv).mp ⟨p,tag,pa⟩)
    exact I.unique pair tag ▸ qb
  exact Z.1.eq_of_same_members _ _ fun p => ⟨dir left right p,dir right left p⟩

variable (h : Dj_host_d κ H) (dh : M.mem D H) (wh : M.mem W H)
  (fh : M.mem f H) (fn : Fn0_d D W f)
include h dh wh fh fn

theoremₛ Dj_read_square_d.no_local_l (s : Dj_read_square_d D f A P)
    (new : ¬ M.mem A H) : ¬ ∃ T, M.mem T H ∧ Dj_on_d W T P := by
  rintro ⟨T,th,read⟩
  obtain_dep ⟨B,bh,tab⟩ := h.pull_square_l Z dh wh fh fn th read
  exact new ((s.unique_l Z fn tab).symm ▸ bh)

theoremₛ Dj_host_d.reindex_onto_l (onto : ∀ u, M.mem u W → ∃ i, M.mem i D ∧ Rd_entry_d i u f)
    (ne : ∃ u, M.mem u W) (eh : M.mem e H) (inj : M.IsSetInjectionFromTo I e D κ) :
    ∃ g, M.mem g H ∧ Fn0_d κ W g ∧ ∀ u, M.mem u W → ∃ i, M.mem i κ ∧ Rd_entry_d i u g := by
  obtain_dep ⟨_,_,oa,lev⟩ := h.2
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ Formula.forallMem (.bound 2) (.imp (rd_entry0_m .newest (.bound 1) (.bound 4))
      (rd_entry0_m .newest (.bound 2) (.bound 5)))
    delta0 := deltaₛ .forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) }
  let ρ : Env M 3 := ⟨Fin.cases D (Fin.cases e (fun _ => f)), fun _ => D⟩
  have read u i : φ.denote ρ u i ↔ ∀ d, M.mem d D → Rd_entry_d d i e → Rd_entry_d d u f := by
    simp only [schema_read, φ, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
      rd_entry0_sat_l Z.1]
    rfl
  have ff := fn0_function_l k fn
  obtain_dep ⟨g,gh,gn,sel⟩ := ja_uniform_l Z oa lev h.1 wh φ ρ
    (Fin.cases dh (Fin.cases eh (fun _ => fh))) (by
      intro i _
      by_cases hit : ∃ d, Rd_entry_d d i e
      · obtain_dep ⟨d,di⟩ := hit
        obtain_dep ⟨u,uw,du⟩ := ff.2.2 d (inj.1.input_mem_of_pairMember di)
        exact ⟨u,uw,(read u i).mpr fun b _ bi => inj.2 d b i di bi ▸ du⟩
      obtain_dep ⟨u,uw⟩ := ne
      exact ⟨u,uw,(read u i).mpr fun d _ di => (hit ⟨d,di⟩).elim⟩)
  refine ⟨g,gh,gn,?_⟩
  intro u uw
  obtain_dep ⟨d,dd,du⟩ := onto u uw
  obtain_dep ⟨i,ik,di⟩ := inj.1.2.2 d dd
  obtain_dep ⟨v,_,iv⟩ := (fn0_function_l k gn).2.2 i ik
  have vu := ff.1.2 d v u (((read v i).mp (sel i v iv)) d dd di) du
  exact ⟨i,ik,vu ▸ iv⟩

end YesMetaZFC.SetTheory.InnerModel
