import YesMetaZFC.SetTheory.Pmax.Parameter.HCFormula

/-! # 守卫编译保留 HC 公式的完整真值 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Relative
universe u
variable {M : Structure.{u}}

noncomputable def Kh_counted_d (ω x : M.Domain) : Prop := ∃ T h, Kc_cover_d ω T h x

noncomputable def Kh_name_d (ω z f g b x : M.Domain) : Prop := ∃ D T F, Kc_iso_d ω z f g b D T F x

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

theorem kc_valid_name_l {ω z A B f g b : M.Domain} (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (hz : ∀ t, ¬ M.mem t z) (zw : M.mem z ω) (Breal : ∀ r, M.mem r B ↔ Fn0_d ω ω r)
    (index : Kc_index_d I ω f g) (bB : M.mem b B) (valid : Rt_truth_d A B kc_valid_t (fun i => [f,g,b].get i)) :
    ∃ x, Kh_counted_d ω x ∧ Kh_name_d ω z f g b x := by
  obtain_dep ⟨D,R,T,F,x,sub,read,h,tr,bij,root,edges⟩ :=
    kc_collapse_l Z hw dc hz zw Breal index ((Breal b).mp bB) valid
  have iso : Kc_iso_d ω z f g b D T F x :=
    ⟨sub,fun i _ => read.carrier i,h.root,tr,fn0_of_function_l kp bij.1.1,bij.2,
      fun i _ j _ v _ => bij.1.2 i j v,root,fun i _ j _ a _ c _ => edges i j a c⟩
  exact_pack ⟨x,⟨T,iso.cover_kp_l kp⟩,D,T,F,iso⟩

theorem kc_guard_truth_l {m : Nat} {A B : M.Domain} (v : Fin m → M.Domain) (p q : Fin m) (b : M.Domain) :
    Rt_truth_d A B (kc_rt_rename_m kc_valid_t (fun k => [p.succ,q.succ,0].get k)) (Fin.cases b v) ↔
      Rt_truth_d A B kc_valid_t (fun i => [v p,v q,b].get i) := by
  refine (kc_rt_rename_truth_l kc_valid_t _ A B _).trans ?_
  have eq : (Fin.cases b v) ∘ (fun k => [p.succ,q.succ,0].get k) = fun i => [v p,v q,b].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))
  exact Iff.of_eq (congrArg (Rt_truth_d A B kc_valid_t) eq)

/-- 量词双向消费真实编码、真实坍塌和合法性守卫。 -/
theorem kc_hc_compile_truth_l {ω z A B : M.Domain} (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (hz : ∀ t, ¬ M.mem t z) (zw : M.mem z ω) (Breal : ∀ r, M.mem r B ↔ Fn0_d ω ω r)
    (sub : M.MemberSubset A B) {n m : Nat} (φ : Kh_form_m n) (p q : Fin m) (t : Fin n → Fin m)
    (v : Fin m → M.Domain) (w : Fin n → M.Domain) (index : Kc_index_d I ω (v p) (v q))
    (names : ∀ i, Kh_name_d ω z (v p) (v q) (v (t i)) (w i)) :
    Rt_truth_d A B (kc_hc_compile_m φ p q t) v ↔ Kh_truth_d A (Kh_counted_d ω) φ w := by
  induction φ generalizing m with
  | falsum => rfl
  | equal i j =>
    obtain_dep ⟨D,T,F,left⟩ := names i
    obtain_dep ⟨E,Y,G,right⟩ := names j
    refine (kc_rt_rename_truth_l kc_eq_t _ A B v).trans ?_
    have eq : v ∘ (fun k => [p,q,t i,t j].get k) = fun k => [v p,v q,v (t i),v (t j)].get k :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)))))
    exact (Iff.of_eq (congrArg (Rt_truth_d A B kc_eq_t) eq)).trans
      (kc_eq_truth_l Z hw index hz zw (fun r => (Breal r).mpr) left right)
  | member i j =>
    obtain_dep ⟨D,T,F,left⟩ := names i
    obtain_dep ⟨E,Y,G,right⟩ := names j
    refine (kc_rt_rename_truth_l kc_mem_t _ A B v).trans ?_
    have eq : v ∘ (fun k => [p,q,t i,t j].get k) = fun k => [v p,v q,v (t i),v (t j)].get k :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)))))
    exact (Iff.of_eq (congrArg (Rt_truth_d A B kc_mem_t) eq)).trans
      (kc_mem_truth_l Z hw index hz zw (fun r => (Breal r).mpr) left right)
  | holds i =>
    obtain_dep ⟨D,T,F,cert⟩ := names i
    refine (kc_rt_rename_truth_l kc_pred_t _ A B v).trans ?_
    have eq : v ∘ (fun k => [p,q,t i].get k) = fun k => [v p,v q,v (t i)].get k :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k))))
    exact (Iff.of_eq (congrArg (Rt_truth_d A B kc_pred_t) eq)).trans
      (kc_pred_truth_l Z hw index.fst hz zw Breal sub cert)
  | neg _ ih => exact not_congr (ih p q t v w index names)
  | conj _ _ ih jh => exact and_congr (ih p q t v w index names) (jh p q t v w index names)
  | @existsE n φ ih =>
    let τ : Fin (n+1) → Fin (m+1) := Fin.cases 0 fun i => (t i).succ
    have child (b x : M.Domain) (h : Kh_name_d ω z (v p) (v q) b x) :
        Rt_truth_d A B (kc_hc_compile_m φ p.succ q.succ τ) (Fin.cases b v) ↔
          Kh_truth_d A (Kh_counted_d ω) φ (Fin.cases x w) :=
        by
          let vb : Fin (m+1) → M.Domain := Fin.cases b v
          let wx : Fin (n+1) → M.Domain := Fin.cases x w
          have idx : Kc_index_d I ω (vb p.succ) (vb q.succ) := index
          have all : ∀ i, Kh_name_d ω z (vb p.succ) (vb q.succ) (vb (τ i)) (wx i) := Fin.cases h names
          exact ih p.succ q.succ τ vb wx idx all
    change (∃ b, M.mem b B ∧
      Rt_truth_d A B (kc_rt_rename_m kc_valid_t (fun k => [p.succ,q.succ,0].get k)) (Fin.cases b v) ∧
      Rt_truth_d A B (kc_hc_compile_m φ p.succ q.succ τ) (Fin.cases b v)) ↔
        ∃ x, Kh_counted_d ω x ∧ Kh_truth_d A (Kh_counted_d ω) φ (Fin.cases x w)
    constructor
    · rintro ⟨b,bB,guard,truth⟩
      obtain_dep ⟨x,hx,name⟩ := kc_valid_name_l Z hw dc hz zw Breal index bB ((kc_guard_truth_l v p q b).mp guard)
      exact ⟨x,hx,(child b x name).mp truth⟩
    · rintro ⟨x,⟨T,h,cover⟩,truth⟩
      obtain_dep ⟨b,D,F,bf,cert⟩ := kc_object_encode_l Z hw zw index cover
      have valid := cert.valid_l Z (A := A) hw hz zw Breal index bf.1
      exact ⟨b,(Breal b).mpr bf.1,(kc_guard_truth_l v p q b).mpr valid,(child b x ⟨D,T,F,cert⟩).mpr truth⟩

end YesMetaZFC.SetTheory.Pmax
