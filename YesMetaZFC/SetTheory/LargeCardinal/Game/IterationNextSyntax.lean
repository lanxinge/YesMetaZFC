import YesMetaZFC.SetTheory.LargeCardinal.Game.ArchiveEdge
import YesMetaZFC.SetTheory.LargeCardinal.Game.RestartLinkSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Game.ArchiveSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Game.IterationStep
import YesMetaZFC.SetTheory.LargeCardinal.Game.IterationSyntax

/-! # 同一原奇数边上的完整三图方程编码 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Tg_archive_step_native_d / tg_archive_step_m (s:13 t:13 j) in M using I satisfies tg_archive_step_read_l :=
  ⟪∃ v : 54, ∃ w : 54, ∃ a : 5,
    tg_saved_code_sat_l(s[2] , s[3] , s[4] , s[8] , s[9] , v) ∧ tg_saved_code_sat_l(t[2] , t[3] , t[4] , t[8] , t[9] , w) ∧
    (⋀ᶠ i : 5, esp_pair(v[⌜[19,22,40,41,42].get i⌝ₛ] , a[i] , j)) ∧ tg_restart_link_sat_l(t[2] , t[3] , a, w)⟫

end

@[simp] theorem tg_archive_step_closed_l {d} (s t : Fin 13 → Term d) (j : Term d)
    (hs : ∀ i, (s i).freeSupport = []) (ht : ∀ i, (t i).freeSupport = []) (hj : j.freeSupport = []) :
    (tg_archive_step_m s t j).FreeClosed := by
  simp -implicitDefEqProofs [hs, ht, hj]

theorem tg_archive_step_sat_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    {d} (ρ : Env M d) (s t : Fin 13 → Term d) (j : Term d) :
    Formula.satisfies ρ (tg_archive_step_m s t j) ↔
      Tg_archive_step_d I (Tg_archive_row_d.from_values_d (fun i => (s i).eval ρ))
        (Tg_archive_row_d.from_values_d (fun i => (t i).eval ρ)) (j.eval ρ) := by
  rw [tg_archive_step_read_l I hE]
  unfold Tg_archive_step_d
  constructor
  · rintro ⟨v,w,a,cv,cw,points,link⟩
    exact_pack ⟨v,w,cv,cw,a,points,link⟩
  · rintro ⟨v,w,cv,cw,a,points,link⟩
    exact_pack ⟨v,w,a,cv,cw,points,link⟩

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Tg_archive_reset_native_d / tg_archive_reset_m (t:13 S j) in M using I satisfies tg_archive_reset_read_l :=
  ⟪∃ x3 : 54, tg_saved_code_sat_l(t[2] , t[3] , t[4] , t[8] , t[9] , x3) ∧ (esp_pair(S, x3[19] , j) ∧
    esp_eq(x3[22] , x3[17]) ∧ esp_eq(x3[40] , x3[17]) ∧ esp_eq(x3[41] , x3[17]) ∧ esp_eq(x3[42] , x3[17]))⟫

end

@[simp] theorem tg_archive_reset_closed_l {d} (t : Fin 13 → Term d) (S j : Term d)
    (ht : ∀ i, (t i).freeSupport = []) (hS : S.freeSupport = []) (hj : j.freeSupport = []) :
    (tg_archive_reset_m t S j).FreeClosed := by
  simp -implicitDefEqProofs [tg_archive_reset_m,Definitional.Formula.FreeClosed,ht,hS,hj]

theorem tg_archive_reset_sat_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    {d} (ρ : Env M d) (t : Fin 13 → Term d) (S j : Term d) :
    Formula.satisfies ρ (tg_archive_reset_m t S j) ↔
      Tg_archive_reset_d I (Tg_archive_row_d.from_values_d (fun i => (t i).eval ρ)) (S.eval ρ) (j.eval ρ) := by
  simp (disch := assumption) only [tg_archive_reset_read_l (I := I), Tg_archive_reset_native_d, Tg_archive_reset_d]
  rfl

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 实际选行和原奇数边的一阶编码 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

section
variable (I : kpair_convention_l.Interpretation M)

private set_predicate Tg_parent_old_native_d / tg_parent_old_m (v:29 a:46 k j t:13) in M using I satisfies tg_parent_old_read_l :=
  ⟪∃ l : 15, l[13] ∈ v[27] ∧ esp_pair(l[13] , a[22] , v[3]) ∧ esp_pair(l[13] , l[14] , v[13]) ∧
    rt_tuple_sat_l(selectₛ(l, fun (i : Fin 13) => i.castAdd 2) , l[14]) ∧ esp_eq(l[0] , k) ∧ tg_archive_step_sat_l(selectₛ(l, fun (i : Fin 13) => i.castAdd 2) , t, j)⟫

end

private theorem tg_parent_old_closed_l {d} (v : Fin 29 → Term d) (a : Fin 46 → Term d)
    (k j : Term d) (t : Fin 13 → Term d)
    (hv : ∀ i, (v i).freeSupport = []) (ha : ∀ i, (a i).freeSupport = [])
    (hk : k.freeSupport = []) (hj : j.freeSupport = []) (ht : ∀ i, (t i).freeSupport = []) :
    (tg_parent_old_m v a k j t).FreeClosed := by
  simp -implicitDefEqProofs [tg_parent_old_m,Definitional.Formula.FreeClosed,hv,ha,hk,hj,ht]

private theorem tg_parent_old_sat_l (I : kpair_convention_l.Interpretation M) (hE : Extensional M)
    {d} (ρ : Env M d) (v : Fin 29 → Term d) (a : Fin 46 → Term d) (k j : Term d) (t : Fin 13 → Term d) :
    Formula.satisfies ρ (tg_parent_old_m v a k j t) ↔
      ∃ l r, ∃ s : Tg_archive_row_d M.Domain,
        M.mem l ((v 27).eval ρ) ∧ M.PairMember I l ((a 22).eval ρ) ((v 3).eval ρ) ∧
        M.PairMember I l r ((v 13).eval ρ) ∧ Rt_tuple_d s.values_d r ∧ s.i = k.eval ρ ∧
        Tg_archive_step_d I s (Tg_archive_row_d.from_values_d (fun i => (t i).eval ρ)) (j.eval ρ) := by
  simp (disch := assumption) only [tg_parent_old_read_l (I := I), Tg_parent_old_native_d]
  constructor
  · rintro ⟨u,hl,point,entry,code,eq,step⟩
    refine_pack ⟨u 13,u 14,Tg_archive_row_d.from_values_d (fun i => u (i.castAdd 2)),hl,point,entry,?_,eq,step⟩
    exact Eq.mpr (congrArg (fun w => Rt_tuple_d (M := M) w (u 14)) (Tg_archive_row_d.values_from_l _)) code
  · rintro ⟨l,r,s,hl,point,entry,code,eq,step⟩
    let u : Fin 15 → M.Domain := Fin.addCases (motive := fun _ => M.Domain) s.values_d (fun i => [l,r].get i)
    have coords : (fun i : Fin 13 => u (i.castAdd 2)) = s.values_d :=
      funext (fun i => Fin.addCases_left (m := 13) (n := 2) (motive := fun _ => M.Domain)
        (left := s.values_d) (right := fun i : Fin 2 => [l,r].get i) i)
    refine_pack ⟨u,hl,point,entry,?_,eq,?_⟩
    · exact Eq.mpr (congrArg (fun v => Rt_tuple_d v r) coords) code
    · have row : Tg_archive_row_d.from_values_d (fun i => u (i.castAdd 2)) = s :=
        (congrArg Tg_archive_row_d.from_values_d coords).trans (Tg_archive_row_d.from_values_l s)
      exact row.symm ▸ step

section
variable (hZF : M.Models ZF)

set_predicate Tg_iteration_parent_native_d / tg_iteration_parent_m (v:29 a:46 k G t:13) in M using hZF, hZF.1, (ZF.modelsKP hZF), (kp_pair_l (ZF.modelsKP hZF)) satisfies tg_iteration_parent_read_l :=
  ⟪∃ x5, It_map_d(G, k, v[6] , x5) ∧ (esp_eq(a[23] , a[1]) ∧ esp_eq(k, v[7]) ∧
    tg_archive_reset_sat_l(t, a[7] , x5) ∨ ¬ esp_eq(a[23] , a[1]) ∧ tg_parent_old_sat_l(v, a, k, x5, t))⟫

end

@[simp] theorem tg_iteration_parent_closed_l {d} (v : Fin 29 → Term d) (a : Fin 46 → Term d)
    (k G : Term d) (t : Fin 13 → Term d)
    (hv : ∀ i, (v i).freeSupport = []) (ha : ∀ i, (a i).freeSupport = [])
    (hk : k.freeSupport = []) (hG : G.freeSupport = []) (ht : ∀ i, (t i).freeSupport = []) :
    (tg_iteration_parent_m v a k G t).FreeClosed := by
  simp -implicitDefEqProofs [tg_iteration_parent_m,Definitional.Formula.FreeClosed,hv,ha,hk,hG,ht]

theorem tg_iteration_parent_sat_l (hZF : M.Models ZF) {d} (ρ : Env M d)
    (v : Fin 29 → Term d) (a : Fin 46 → Term d) (k G : Term d) (t : Fin 13 → Term d) :
    Formula.satisfies ρ (tg_iteration_parent_m v a k G t) ↔
      Tg_iteration_parent_d hZF (fun i => (v i).eval ρ) (fun i => (a i).eval ρ) (k.eval ρ) (G.eval ρ)
        (Tg_archive_row_d.from_values_d (fun i => (t i).eval ρ)) := by
  simp (disch := first | assumption | exact hZF.1) only [tg_iteration_parent_read_l, Tg_iteration_parent_native_d, Tg_iteration_parent_d]
  rfl

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 同一次两步延伸、原局追加和新档案的一阶编码 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

private set_predicate Tg_iteration_tail_native_d / tg_iteration_tail_m (ω x v:29 w:29 a:46 k G) in M using hZF, hZF.1, I satisfies tg_iteration_tail_read_l :=
  ⟪∃ u : 15, fseq_end_sat_l(ω, w[28] , v[28] , u[14]) ∧
    (Descriptive.gm_even_sat_l(ω, v[27]) → esp_eq(u[14] , x)) ∧
    esp_eq(u[0] , v[6]) ∧ rt_tuple_sat_l(selectₛ(u, fun (i : Fin 13) => i.castAdd 2) , u[13]) ∧
    tg_iteration_parent_sat_l(v, a, k, G, selectₛ(u, fun (i : Fin 13) => i.castAdd 2)) ∧
    (∀ l t, esp_pair(l, t, w[13]) ↔ esp_pair(l, t, v[13]) ∨ esp_eq(l, v[27]) ∧ esp_eq(t, u[13]))⟫

private theorem tg_iteration_tail_closed_l {d} (ω x : Term d) (v w : Fin 29 → Term d)
    (a : Fin 46 → Term d) (k G : Term d) (hω : ω.freeSupport = []) (hx : x.freeSupport = [])
    (hv : ∀ i, (v i).freeSupport = []) (hw : ∀ i, (w i).freeSupport = [])
    (ha : ∀ i, (a i).freeSupport = []) (hk : k.freeSupport = []) (hG : G.freeSupport = []) :
    (tg_iteration_tail_m ω x v w a k G).FreeClosed := by
  simp -implicitDefEqProofs [hω, hx, hv, hw, ha, hk, hG]

private theorem tg_iteration_tail_sat_l {d} (ρ : Env M d) (ω x : Term d) (v w : Fin 29 → Term d)
    (a : Fin 46 → Term d) (k G : Term d) : Formula.satisfies ρ (tg_iteration_tail_m ω x v w a k G) ↔
      ∃ y, Fseq_end_d I (ω.eval ρ) ((w 28).eval ρ) ((v 28).eval ρ) y ∧
        (Descriptive.Gm_even_d I (ω.eval ρ) ((v 27).eval ρ) → y = x.eval ρ) ∧
        ∃ s : Tg_archive_row_d M.Domain, ∃ r, s.i = (v 6).eval ρ ∧ Rt_tuple_d s.values_d r ∧
          Tg_iteration_parent_d hZF (fun i => (v i).eval ρ) (fun i => (a i).eval ρ) (k.eval ρ) (G.eval ρ) s ∧
          (∀ l t, M.PairMember I l t ((w 13).eval ρ) ↔ M.PairMember I l t ((v 13).eval ρ) ∨ l = (v 27).eval ρ ∧ t = r) := by
  rw [tg_iteration_tail_read_l hZF]
  constructor
  · rintro ⟨u,ends,even,index,code,parent,entries⟩
    refine_pack ⟨u 14,ends,even,Tg_archive_row_d.from_values_d (fun i => u (i.castAdd 2)),u 13,index,?_,parent,entries⟩
    exact Eq.mpr (congrArg (fun w => Rt_tuple_d (M := M) w (u 13)) (Tg_archive_row_d.values_from_l _)) code
  · rintro ⟨y,ends,even,s,r,index,code,parent,entries⟩
    let u : Fin 15 → M.Domain := Fin.addCases (motive := fun _ => M.Domain) s.values_d (fun i => [r,y].get i)
    have coords : (fun i : Fin 13 => u (i.castAdd 2)) = s.values_d :=
      funext (fun i => Fin.addCases_left (m := 13) (n := 2) (motive := fun _ => M.Domain)
        (left := s.values_d) (right := fun i : Fin 2 => [r,y].get i) i)
    have row := (congrArg Tg_archive_row_d.from_values_d coords).trans (Tg_archive_row_d.from_values_l s)
    exact_pack ⟨u,ends,even,index,Eq.mpr (congrArg (fun v => Rt_tuple_d v r) coords) code,row.symm ▸ parent,entries⟩

set_predicate Tg_iteration_next_native_d / tg_iteration_next_m (ω c x v:29 w:29 a:46 b:46) in M using hZF, hZF.1, I satisfies tg_iteration_next_read_l :=
  ⟪∃ e : 6,
    (it_tree_sat_l(ω, c, w[7] , e[1] , e[2] , e[3] , e[4]) ∧
      it_extension_sat_l(v[6] , v[7] , e[0] , v[8] , v[9] , v[10] , v[11] , w[7] , e[1] , e[2] , e[3] , e[4]) ∧
      it_extension_sat_l(w[7] , v[6] , v[7] , e[1] , e[2] , e[3] , e[4] , w[6] , w[8] , w[9] , w[10] , w[11]) ∧
      It_map_d(w[10] , v[7] , w[7] , e[5])) ∧
    (⋀ᶠ i : 19, esp_pair(a[⌜i.castAdd 27⌝ₛ] , b[⌜i.castAdd 27⌝ₛ] , e[5])) ∧
    ((∃ t, esp_pair(a[20] , t, e[5]) ∧ ¬ esp_eq(t, b[20]) ∧ (∀ y, y ∈ w[0] → esp_pair(y, t, w[1]) → esp_pair(y, b[20] , w[1]))) ∧
      v[20] ⊆ w[20] ∧ v[22] ⊆ w[22] ∧ v[23] ⊆ w[23] ∧ KP.succ0_sat_l(w[27] , v[27])) ∧
    tg_iteration_tail_sat_l(ω, x, v, w, a, e[0] , e[3])⟫

@[simp] theorem tg_iteration_next_closed_l {d} (ω c x : Term d) (v w : Fin 29 → Term d) (a b : Fin 46 → Term d)
    (hω : ω.freeSupport = []) (hc : c.freeSupport = []) (hx : x.freeSupport = [])
    (hv : ∀ i, (v i).freeSupport = []) (hw : ∀ i, (w i).freeSupport = [])
    (ha : ∀ i, (a i).freeSupport = []) (hb : ∀ i, (b i).freeSupport = []) :
    (tg_iteration_next_m ω c x v w a b).FreeClosed := by
  simp -implicitDefEqProofs [hω, hc, hx, hv, hw, ha, hb]

theorem tg_iteration_next_sat_l {d} (ρ : Env M d) (ω c x : Term d)
    (v w : Fin 29 → Term d) (a b : Fin 46 → Term d) :
    Formula.satisfies ρ (tg_iteration_next_m ω c x v w a b) ↔
      Tg_iteration_next_d hZF (ω.eval ρ) (c.eval ρ) (x.eval ρ)
        (fun i => (v i).eval ρ) (fun i => (w i).eval ρ) (fun i => (a i).eval ρ) (fun i => (b i).eval ρ) := by
  rw [tg_iteration_next_read_l hZF]
  constructor
  · rintro ⟨e,⟨tree,first,second,edge⟩,points,⟨strict,hh,hq,hg,succ⟩,tail⟩
    exact_pack ⟨e 0,e 1,e 2,e 3,e 4,e 5,tree,first,second,edge,points,strict,hh,hq,hg,succ,tail⟩
  · rintro ⟨k,T,Q,G,E,j,tree,first,second,edge,points,strict,hh,hq,hg,succ,tail⟩
    exact ⟨(fun i => [k,T,Q,G,E,j].get i),⟨tree,first,second,edge⟩,points,⟨strict,hh,hq,hg,succ⟩,tail⟩

end YesMetaZFC.SetTheory.LargeCardinal
