import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistorySubsets
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureSeed
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureRegularity
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteSections
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteSpaceCertificate

/-! # 规范迭代中的有限列与末坐标

临界点以下的有限列逐点固定，整张有限函数空间则由层内的递归证书搬运。
对末坐标的判定只需截面表、测度迹和后继箭头的恒等种子。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

set_predicate Dj_seeds_d / dj_seeds_m (K j b n t) in M using I, Z.1 :=
  ⟪Fn0_d(n,b,t) ∧ Formula.satisfies_isIncreasingOrdinalSequence_iff(t,n) ∧
    ∀ l x, Rd_entry_d(l,x,t) → ∃ i ∈ j, Rd_entry_d(i,x,K)⟫

include Z in
theorem Dj_stage_d.tuple_mem_l {ω a X U n s : M.Domain} (st : Dj_stage_d a X U)
    (hw : M.IsOmega ω) (hn : M.mem n ω) (fs : Fn0_d n a s) : M.mem s X := by
  obtain_dep ⟨α, oa, lev⟩ := st.level
  obtain_dep ⟨P, hp, space⟩ := ja_finite_space_l Z hw oa lev st.index hn
  balance [ja_value_trans_l, ((space s).mpr (fn0_function_l k fs)), ZF.models_kpi_l]

namespace Dj_history_d
variable {D X U α L Q G K V i j a Y N c R b T W d S f : M.Domain}
  (h : Dj_history_d k D X U α L Q G K V) (ij : It_map_d G i j f)
  (si : Dj_at_d Q K V i a Y N c R) (sj : Dj_at_d Q K V j b T W d S)
include h ij si sj

theorem entry_image_l {x y u x' y' u' : M.Domain}
    (xx : Rd_entry_d x x' f) (yy : Rd_entry_d y y' f) (uu : Rd_entry_d u u' f) :
    Rd_entry_d x y u ↔ Rd_entry_d x' y' u' := by
  let ρ (x y u : M.Domain) : Env M 3 := ⟨Fin.cases x (Fin.cases y (fun _ => u)), fun _ => u⟩
  let p := rd_entry0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  have read x y u : Formula.satisfies (ρ x y u) p ↔ Rd_entry_d x y u := rd_entry0_sat_l Z.1 ..
  exact (read x y u).symm.trans ((h.delta_l Z ij si sj (p := p) (rd_entry0_delta_l ..)
    (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl) (ρ x y u) (ρ x' y' u')
    (Fin.cases xx (Fin.cases yy (fun _ => uu)))).trans (read x' y' u'))

theorem fn_image_l {x y u x' y' u' : M.Domain}
    (xx : Rd_entry_d x x' f) (yy : Rd_entry_d y y' f) (uu : Rd_entry_d u u' f) :
    Fn0_d x y u ↔ Fn0_d x' y' u' := by
  let ρ (x y u : M.Domain) : Env M 3 := ⟨Fin.cases x (Fin.cases y (fun _ => u)), fun _ => u⟩
  let p := fn0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  have read x y u : Formula.satisfies (ρ x y u) p ↔ Fn0_d x y u := fn0_sat_l Z.1 ..
  exact (read x y u).symm.trans ((h.delta_l Z ij si sj (p := p) (fn0_delta_l ..)
    (fn0_m_freeClosed _ _ _ rfl rfl rfl) (ρ x y u) (ρ x' y' u')
    (Fin.cases xx (Fin.cases yy (fun _ => uu)))).trans (read x' y' u'))

theorem fixed_tuple_l {ω n s : M.Domain} (hw : M.IsOmega ω) (hn : M.mem n ω)
    (fs : Fn0_d n a s) : Rd_entry_d s s f := by
  have st := (h.stages i a Y N c R si).1
  have na := hw.subset_limitOrdinal k st.limit_l n hn
  have nn := h.fixed_l Z ij si.1 na
  have ab := h.critical i j f a b ij si.1 sj.1
  obtain_dep ⟨t, _, st'⟩ := (h.arrow_function_l ij si sj).2.2 s (st.tuple_mem_l Z hw hn fs)
  have ft := (h.fn_image_l Z ij si sj nn ab st').mp fs
  suffices s = t from this.symm ▸ st'
  apply fs.ext_l Z.1 ft
  intro l ln
  obtain_dep ⟨x, xa, lx⟩ := fs.2.1 l ln
  have ll := h.fixed_l Z ij si.1 (st.ordinal.transitive n na l ln)
  have xx := h.fixed_l Z ij si.1 xa
  exact ⟨x, lx, (h.entry_image_l Z ij si sj ll xx st').mp lx⟩

/-- 空间表的像仍列出目标临界点上该内部长度的全部函数。 -/
theorem tuple_space_l {ω n P P' : M.Domain} (hw : M.IsOmega ω) (hn : M.mem n ω)
    (space : M.IsFunctionSpace I P n a) (pp : Rd_entry_d P P' f) :
    M.IsFunctionSpace I P' n b := by
  have st := (h.stages i a Y N c R si).1
  obtain_dep ⟨β, ob, lev⟩ := st.level
  obtain_dep ⟨m, H, J, my, hy, jy, cert⟩ := ja_finite_space_cert_l Z hw ob lev st.index hn space
  have fn := h.arrow_function_l ij si sj
  obtain_dep ⟨m', _, mm⟩ := fn.2.2 m my
  obtain_dep ⟨H', _, hh⟩ := fn.2.2 H hy
  obtain_dep ⟨J', _, jj⟩ := fn.2.2 J jy
  have nn := h.fixed_l Z ij si.1 (hw.subset_limitOrdinal k st.limit_l n hn)
  have ab := h.critical i j f a b ij si.1 sj.1
  let ρ (x p l u v : M.Domain) : Env M 6 := ⟨fun t => [x,n,p,l,u,v].get t, fun _ => x⟩
  let φ := ra_fs_cert_m (.bound 0 : Term 6) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
  have read x p l u v : Formula.satisfies (ρ x p l u v) φ ↔ Ra_fs_cert_d x n p l u v :=
    ra_fs_cert_sat_l Z.1 ..
  have test := h.delta_l Z ij si sj (p := φ) (ra_fs_cert_delta_l ..)
    (by simp -implicitDefEqProofs [φ]) (ρ a P m H J) (ρ b P' m' H' J')
    (Fin.cases ab (Fin.cases nn (Fin.cases pp (Fin.cases mm
      (Fin.cases hh (Fin.cases jj (fun t => t.elim0)))))))
  exact ((read b P' m' H' J').mp (test.mp ((read a P m H J).mpr cert))).space_l Z hw

/-- 迹先限制在阶段载体上，再限制在纤维集上，与直接取迹相同。 -/
theorem cut_image_l {H J H' J' : M.Domain} (hh : Rd_entry_d H H' f) (jj : Rd_entry_d J J' f)
    (cut : Ra_cut_d N H J) : Ra_cut_d W H' J' := by
  obtain_dep ⟨st, A, src⟩ := h.stages i a Y N c R si
  obtain_dep ⟨en, B, dst⟩ := h.stages j b T W d S sj
  obtain_dep ⟨_, _, lev⟩ := st.level
  obtain_dep ⟨_, _, lev'⟩ := en.level
  have ty := ja_value_trans_l (ZF.models_kpi_l Z) lev
  have tt := ja_value_trans_l (ZF.models_kpi_l Z) lev'
  have g := (h.elementary_l Z).arrows i j f c Y A R d T B S ij si.2.2.1 sj.2.2.1 src.2 dst.2
  have restrict {N Y A H J : M.Domain} (tr : M.TransitiveSet Y) (hy : M.mem H Y) (q : Ra_cut_d N Y A) :
      Ra_cut_d N H J ↔ Ra_cut_d A H J := by
    rw [ra_cut_iff_l, ra_cut_iff_l]
    exact forall_congr' fun x => iff_congr Iff.rfl (and_congr_right fun hx =>
      (((ra_cut_iff_l.mp q) x).trans (and_iff_right (tr H hy x hx))).symm)
  exact (restrict tt (g.inject.1.output_mem_of_pairMember hh) dst.1).mpr
    (((g.s0_l I).cut_l I k src.2 dst.2 ty tt hh jj).mp
      ((restrict ty (g.inject.1.input_mem_of_pairMember hh) src.1).mp cut))

theorem last_table_l {n P P' E E' H H' J J' B B' : M.Domain}
    (na : M.mem n a) (pp : Rd_entry_d P P' f) (ee : Rd_entry_d E E' f)
    (hh : Rd_entry_d H H' f) (jj : Rd_entry_d J J' f) (bb : Rd_entry_d B B' f)
    (tab : Ra_last_table_d a n P E H J B) : Ra_last_table_d b n P' E' H' J' B' := by
  let ρ (x p r u v w : M.Domain) : Env M 7 := ⟨fun t => [x,n,p,r,u,v,w].get t, fun _ => x⟩
  let φ := ra_last_table_m (.bound 0 : Term 7) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
  have read x p r u v w : Formula.satisfies (ρ x p r u v w) φ ↔ Ra_last_table_d x n p r u v w :=
    ra_last_table_sat_l Z.1 ..
  have ab := h.critical i j f a b ij si.1 sj.1
  have nn := h.fixed_l Z ij si.1 na
  have test := h.delta_l Z ij si sj (p := φ) (ra_last_table_delta_l ..)
    (by simp -implicitDefEqProofs [φ]) (ρ a P E H J B) (ρ b P' E' H' J' B')
    (Fin.cases ab (Fin.cases nn (Fin.cases pp (Fin.cases ee (Fin.cases hh
      (Fin.cases jj (Fin.cases bb (fun t => t.elim0))))))))
  exact (read b P' E' H' J' B').mp (test.mp ((read a P E H J B).mpr tab))

/-- 在实际后继处追加源临界点，恰好检验旧截面是否属于测度。 -/
theorem last_seed_l {ω n P E E' H J B s t : M.Domain}
    (hw : M.IsOmega ω) (hn : M.mem n ω) (next : Dj_succ_d a Y N b T W f)
    (hy : M.mem H Y) (cut : Ra_cut_d N H J) (tab : Ra_last_table_d a n P E H J B)
    (ee : Rd_entry_d E E' f) (sp : M.mem s P) (fs : Fn0_d n a s) (app : Ra_fs_append_d n s t a) :
    M.mem t E' ↔ M.mem s B := by
  have st := (h.stages i a Y N c R si).1
  obtain_dep ⟨_, _, lev⟩ := st.level
  obtain_dep ⟨A, ah, sub, row, mark⟩ := tab.2 s sp
  obtain_dep ⟨A', _, aa⟩ := (h.arrow_function_l ij si sj).2.2 A (ja_value_trans_l (ZF.models_kpi_l Z) lev H hy A ah)
  have seed := next.seed_l Z st aa sub
  have nn := h.fixed_l Z ij si.1 (hw.subset_limitOrdinal k st.limit_l n hn)
  have ss := h.fixed_tuple_l Z ij si sj hw hn fs
  have ab := h.critical i j f a b ij si.1 sj.1
  let ρ (x u r : M.Domain) : Env M 5 := ⟨fun l => [x,u,r,n,s].get l, fun _ => x⟩
  let φ := ra_last_row_m (.bound 0 : Term 5) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have read x u r : Formula.satisfies (ρ x u r) φ ↔ Ra_last_row_d x u r n s := ra_last_row_sat_l Z.1 ..
  have test := h.delta_l Z ij si sj (p := φ) (ra_last_row_delta_l ..)
    (by simp -implicitDefEqProofs [φ]) (ρ a A E) (ρ b A' E')
    (Fin.cases ab (Fin.cases aa (Fin.cases ee (Fin.cases nn (Fin.cases ss (fun l => l.elim0))))))
  have atSeed := (read b A' E').mp (test.mp ((read a A E).mpr row)) a (dj_succ_stage_l Z st next).2.1
  refine Iff.symm <| mark.trans (((ra_cut_iff_l.mp cut A).trans (and_iff_right ah)).trans
    (seed.trans (atSeed.trans ?_)))
  exact ⟨fun ⟨v, ve, av⟩ => av.unique_l Z.1 app ▸ ve, fun te => ⟨t, te, app⟩⟩

end Dj_history_d
end YesMetaZFC.SetTheory.InnerModel
