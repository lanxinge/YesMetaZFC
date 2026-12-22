import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTheoryImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDefinable

/-! # 在较高层计算整份内部主码真值

将界 b、参数 q 和条目 z 配成一个三元组。统一的 Σ₁ 真值式把这些真三元组
定义成小载体的子集。若载体和解释谓词均在上层，真值图也在上层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}
variable {z' T' A' Y' B' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ rth_at_delta_l {d} (P b q z : Term d) :
    (rth_at_m P b q z).IsDelta0 :=
  .existsMem _ (rd_triple0_delta_l ..)

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (ly : Ja_value_d B β Y)
    (sy : Spred_d I e Y B S)
local_alias "N₀" => smdl_structure_l I (R := S) sy.1.2.1
include hw ob ly sy

theoremₛ ja_inner_master_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (yy : M.mem Y X) (bx : M.mem B X) :
    ∃ P, M.mem P X ∧ ∀ b q z, M.mem b Y → M.mem q Y → M.mem z Y →
      (Rth_at_d P b q z ↔ Ra_mc_row_d k ω e Y b q z) := by
  have ty := ja_value_trans_l K ly
  have cy := ja_value_closed_l K ob ly
  obtain ⟨φ,hφ,cφ,uniform⟩ := ra_mc_formula_l Z hw
  have test := uniform ob ly sy cy
  let arg : Fin 3 → Term 4 := fun i => .bound (([0,2,1] : List (Fin 4)).get i)
  let tag : Formula 1 4 := rd_triple0_m (.bound 3) (.bound 2) (.bound 1) .newest
  have dt : tag.IsDelta0 := rd_triple0_delta_l ..
  have ct : tag.FreeClosed := by simp -implicitDefEqProofs [tag]
  obtain ⟨ψ,hψ,cψ,read⟩ := pr_s1_guard_l (.pure dt) (pr_base_closed_l _ ct) (hφ.bind_l arg)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed arg (fun _ => rfl) φ).mpr cφ)
  obtain_dep ⟨p,py⟩ := sy.1.2.1
  let η : Env N₀ 0 := ⟨Fin.elim0,fun _ => ⟨p,py⟩⟩
  obtain_dep ⟨u,n,F,r,i,m,s,ha,iw,mw,fn,run⟩ := pr_s1_query_l Z hw sy ty (fun _ h => h) py
    (p := .existsE (.existsE (.existsE ψ))) (.existsE (.existsE (.existsE hψ))) cψ η (fun j => j.elim0)
  obtainₛ P,cut := ⟪w ∈ Y | Ssk_wit_d(ω,e,Y,p,u,i,s,w)⟫ using I
  have defP : Ra_s1_subset_d I ω e Y Y P := ⟨u,n,F,r,m,s,p,i,ha,mw,fn,py,iw,cut⟩
  have sy' := ja_rel_mem_l Z oa lx yy bx sy
  have px := (defP.def_l I).mem_l Z hw oa lx yy sy' yy (fun _ h => h) sy.1
  have row (w b q z : N₀.Domain) :
      Formula.satisfies ((((η.push w).push b).push q).push z) ψ ↔
        Rd_triple_d w.val b.val q.val z.val ∧ Ra_mc_row_d k ω e Y b.val q.val z.val := by
    let ξ := (((η.push w).push b).push q).push z
    exact (read ξ).trans (and_congr
      ((pr_base_sat_l I k sy ty ξ tag dt).trans (rd_triple0_sat_l Z.1 _ (.bound 3) (.bound 2) (.bound 1) .newest))
      ((Formula.satisfies_bind_closed_l ⟨φ,cφ⟩ ξ .newest arg).trans (test _)))
  refine ⟨P,px,?_⟩
  intro b q z by' qy zy
  constructor
  · rintro ⟨w,wp,code⟩
    have ⟨wy,yes⟩ := (cut w).mp wp
    have eval := (run ⟨w,wy⟩).mp yes
    simp only [Formula.satisfies_exists_iff] at eval
    obtain ⟨b',q',z',ok⟩ := eval
    have ⟨tag',hit⟩ := (row _ b' q' z').mp ok
    obtain ⟨eb,eq,ez⟩ := tag'.unique_l code
    exact eb ▸ eq ▸ ez ▸ hit
  · intro hit
    obtain_dep ⟨w,code⟩ := pc_triple_exists_l k b q z
    have wy := cy.1 .triple b q z by' qy zy w (rd_triple_value_l Z.1 code)
    refine ⟨w,(cut _).mpr ⟨wy,(run ⟨w,wy⟩).mpr ?_⟩,code⟩
    simp only [Formula.satisfies_exists_iff]
    exact ⟨⟨b,by'⟩,⟨q,qy⟩,⟨z,zy⟩,(row ..).mpr ⟨code,hit⟩⟩

private set_predicate Rth_inner_row_d / rth_inner_row_m (Y P δ a p z) in M using (Extensional M) :=
  ⟪∃ b ∈ δ, ∃ q ∈ Y, ∃ T ∈ Y, (∀ u ∈ Y, u ∈ T ↔ Rth_at_d(P,b,q,u)) ∧
    ∃ v ∈ Y, Se_quad_d(v,p,b,q,T) ∧ Rth_at_d(P,a,v,z)⟫

omit hw ob ly sy in
private theoremₛ rth_inner_row_delta_l {d} (Y P δ a p z : Term d) :
    (rth_inner_row_m Y P δ a p z).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (.forallMem _ (.iff (.mem ..) (rth_at_delta_l ..)))
    (.existsMem _ (.conj (se_quad_delta_l ..) (rth_at_delta_l ..))))))

omit sy in
private theoremₛ rth_inner_row_l (dy : M.MemberSubset δ Y) (ay : M.mem a Y) (zy : M.mem z Y)
    (read : ∀ b q z, M.mem b Y → M.mem q Y → M.mem z Y →
      (Rth_at_d P b q z ↔ Ra_mc_row_d k ω e Y b q z)) :
    Rth_cut_row_d k ω e Y δ a p z ↔ Rth_inner_row_d Y P δ a p z := by
  have ty := ja_value_trans_l K ly
  constructor
  · rintro ⟨b,bd,q,qy,T,tt,tab,v,vy,code,yes⟩
    exact ⟨b,bd,q,qy,T,tt,fun u uy => (tab u).trans (read b q u (dy _ bd) qy uy).symm,
      v,vy,code,(read a v z ay vy zy).mpr yes⟩
  · rintro ⟨b,bd,q,qy,T,tt,check,v,vy,code,yes⟩
    refine ⟨b,bd,q,qy,T,tt,?_,v,vy,code,(read a v z ay vy zy).mp yes⟩
    obtain_dep ⟨Q,tab⟩ := ra_mc_exists_l Z (c := e) (C := Y) (ρ := b) (p := q) hw
    obtain_dep ⟨i,zero,_⟩ := hw.1.1
    have base : Rth_table_d k ω e Y b i b q Q := .inl ⟨zero,tab⟩
    have by' := dy b bd
    have sub := base.bounded_l Z hw (ja_value_closed_l K ob ly).1
      (ja_nat_subset_l Z hw ly by') (ty _ by')
    intro u
    have test uy := (check u uy).trans (read b q u by' qy uy)
    exact ⟨fun h => (test (ty _ tt _ h)).mp h,fun h => (test (sub _ ((tab u).mpr h))).mpr h⟩

/-- 小载体可以按外部给定的序数截点解释第二行。只要待分离的域已在上层，就能在上层收集。 -/
theoremₛ ja_inner_second_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (yy : M.mem Y X) (bx : M.mem B X) (od : M.IsOrdinal δ) (dy : M.MemberSubset δ Y)
    (ay : M.mem a Y) (py : M.mem p Y) (nx : M.mem N X) (ny : M.MemberSubset N Y)
    (read : ∀ z, M.mem z t ↔ M.mem z N ∧ Rth_cut_row_d k ω e Y δ a p z) : M.mem t X := by
  have tx := ja_value_trans_l K lx
  obtain_dep ⟨P,px,table⟩ := ja_inner_master_l Z hw ob ly sy oa lx yy bx
  obtain_dep ⟨τ,τx,height⟩ := ja_ordinal_part_l Z oa lx yy
  have ot := (Ra_height_d.nonempty_limit_l Z ob ly (show Ra_height_d τ Y from height) ay).1
  have dx : M.mem δ X := by
    rcases KP.ordinal_trichotomy_l k od ot with eq | lt | gt
    · exact eq.symm ▸ τx
    · exact tx τ τx δ lt
    · exact (KP.mem_irrefl_d k τ ((height τ).mpr ⟨dy _ gt,ot⟩)).elim
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ rth_inner_row_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ rth_inner_row_delta_l .. }
  let η : Env M 5 := ⟨fun i => [Y,P,δ,a,p].get i,fun _ => X⟩
  have sat z : φ.denote η z ↔ Rth_inner_row_d Y P δ a p z := readₛ rth_inner_row_sat_l Z.1 ..
  obtain_dep ⟨W,wx,sep⟩ := ja_separation_l Z oa lx nx φ η
    (Fin.cases yy (Fin.cases px (Fin.cases dx (Fin.cases (tx _ yy _ ay) (Fin.cases (tx _ yy _ py)
      (fun i => i.elim0))))))
  have eq : t = W := Z.1.eq_of_same_members t W fun z => (read z).trans
    ((and_congr_right fun zn =>
      (rth_inner_row_l Z hw ob ly dy ay (ny _ zn) table).trans (sat z).symm).trans (sep z).symm)
  exact eq.symm ▸ wx

end YesMetaZFC.SetTheory.InnerModel
