import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderBase
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTransitiveKP
import YesMetaZFC.Model.SetTheory.LevyReflection.SmallImage

/-! # 以反例壳本身为低表的载体

反射壳是传递 KPi 模型。对序数上的有界关系取最小值，便得到投影所需的
选择函数。此处不要求反射壳具备全局良序或任何额外反射公式。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω B j N v δ : M.Domain} {Φ : List Lr_formula}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (h : Lr_map_d k ω B j Φ)
include h

private theoremₛ lr_box_l {x} (xb : M.mem x B) :
    ∃ T, M.mem T B ∧ M.TransitiveSet T ∧ M.mem x T := by
  obtain_dep ⟨T,tr,xt⟩ := KPi.transitive_cover_l h.native ⟨x,xb⟩
  exact ⟨T.val,T.property,fun y hy z hz =>
    tr ⟨y,h.trans _ T.property _ hy⟩ hy ⟨z,h.trans y (h.trans _ T.property _ hy) z hz⟩ hz,xt⟩

theoremₛ lr_frame_l (hw : M.IsOmega ω) (inj : M.IsSetInjectionFromTo I j B N)
    (ov : M.IsOrdinal v) (vd : Rd_entry_d v δ j) : Dj_frame_d k v B δ N j := by
  have cl := rt_rd_closed_l h.trans h.ne_l (KPi.models_iff_l.mp h.native).1 k
  refine ⟨vd,inj,cl,fun {_ φ} d c => h.delta_l Z hw φ c d,?_,?_⟩
  · intro U ub n φ ρ par
    obtain_dep ⟨T,tb,tr,ut⟩ := lr_box_l Z h ub
    obtain_dep ⟨H,hb,th,sub,all⟩ := rd_finite_enclosed_l k cl tb tr (List.ofFn ρ.bound) (by
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact lr_box_l Z h (par i))
    exact rd_separation_l k cl h.trans hb th φ ρ (fun i => all _ (List.mem_ofFn.mpr ⟨i,rfl⟩)) (sub U ut)
  intro n φ ρ par total
  -- 在 v × v 上用有界式直接取每个非空纤维的最小元。
  let ψ : Delta0BinarySchema n := {
    code := closedₛ .conj
      (binary_pred_m φ.toBinarySchema (fun i => .bound i.succ.succ) .newest (.bound 1))
      (Formula.forallMem .newest (.neg
        (binary_pred_m φ.toBinarySchema (fun i => .bound i.succ.succ.succ) .newest (.bound 2))))
    delta0 := deltaₛ .conj (φ.delta0.bind_l _) (.forallMem _ (.neg (φ.delta0.bind_l _))) }
  have test i x : ψ.denote ρ i x ↔ φ.denote ρ x i ∧ ∀ y, M.mem y x → ¬ φ.denote ρ y i := by
    simp only [ψ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_forallMem_iff,
      Formula.satisfies_neg_iff,binary_pred_sat_l]
    rfl
  obtain_dep ⟨f,rel⟩ := rw_rel_exists_l k ψ ρ v
  obtain_dep ⟨T,tb,_,ft⟩ := rw_rel_enclosed_l k cl h.trans ψ ρ
    (fun i => lr_box_l Z h (par i)) (lr_box_l Z h (h.src_l vd)) rel
  have edge i x := (rel.entry_l k (x := i) (y := x)).trans
    (and_congr_right fun _ => and_congr_right fun _ => test i x)
  refine ⟨f,h.trans T tb f ft,⟨?_,?_,?_⟩,fun i x ix => ((edge i x).mp ix).2.2.1⟩
  · intro p pf
    obtain_dep ⟨i,iv,x,xv,tag,_⟩ := (rel p).mp pf
    exact ⟨i,iv,x,xv,tag⟩
  · intro i iv
    obtain_dep ⟨x,xv,ok⟩ := total i iv
    let χ : Delta0UnarySchema (n+1) := {
      code := closedₛ binary_pred_m φ.toBinarySchema (fun i => .bound i.succ.succ) .newest (.bound 1)
      delta0 := deltaₛ φ.delta0.bind_l _ }
    obtain_dep ⟨A,sep⟩ := KP.separation_exists_d k χ (ρ.push i) v
    have read y : M.mem y A ↔ M.mem y v ∧ φ.denote ρ y i := by
      rw [sep y]
      simp only [χ,schema_eval,binary_pred_sat_l]
      rfl
    obtain_dep ⟨a,ha,min⟩ := KP.mem_minimal_exists_d k ⟨x,(read x).mpr ⟨xv,ok⟩⟩
    have hit := (read a).mp ha
    exact ⟨a,hit.1,(edge i a).mpr ⟨iv,hit.1,hit.2,fun y ya hy =>
      min y ((read y).mpr ⟨ov.transitive a hit.1 y ya,hy⟩) ya⟩⟩
  · intro i _ a av b bv ia ib
    have x := ((edge i a).mp ia).2.2
    have y := ((edge i b).mp ib).2.2
    exact (ov.compare_eq_l Z.1 av bv).resolve_right fun h =>
      h.elim (fun ab => y.2 a ab x.1) (fun ba => x.2 b ba y.1)

end YesMetaZFC.SetTheory.InnerModel
