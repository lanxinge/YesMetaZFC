import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTestCoordinates
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDeltaCompile

/-! # 带谓词 Łoś 定理的两个输入

只需单个谓词原子的读法，以及允许带谓词的逐点 Σ₁ 选择。
源和目标的谓词都可为外部集合。固定谓词时由固定点直接得到原子读法。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω R η L a X Y N r Ξ c S d V T : M.Domain} {n : Nat}

section
variable {l : M.Models KP}
local_alias "I" => kp_pair_l l
variable (t : Dj_collapse_m l R η L a X N r Ξ) (src : Spred_d I c X R S) (dst : Spred_d I d t.U V T)
local_alias "Src" => smdl_structure_l I (R := S) src.1.2.1
local_alias "Dst" => smdl_structure_l I (R := T) dst.1.2.1

def Dj_collapse_m.truth_d (φ : Formula 1 n) : Prop :=
  ∀ s : Dj_site_m t, ∀ f : Fin n → M.Domain, (∀ j, M.mem (f j) s.W) → ∀ σ : Env Dst n,
    (∀ j, Dj_output_d t.F t.B (f j) s.ξ (σ.bound j).val) →
    Dj_at_seed_d r s.ξ fun i => ∀ ρ : Env Src n,
      (∀ j, Rd_entry_d i (ρ.bound j).val (f j)) → (Formula.satisfies ρ φ ↔ Formula.satisfies σ φ)

structure Dj_pred_los_d (t : Dj_collapse_m l R η L a X N r Ξ) (src : Spred_d I c X R S)
    (dst : Spred_d I d t.U V T) : Prop where
  predicate : ∀ (s : Dj_site_m t) ⦃f y⦄, M.mem f s.W → Dj_output_d t.F t.B f s.ξ y →
    Dj_at_seed_d r s.ξ (fun i => ∀ x, Rd_entry_d i x f → (M.mem x R ↔ M.mem y V))
  select : ∀ (s : Dj_site_m t) {n} (f : Fin n → M.Domain), (∀ j, M.mem (f j) s.W) →
    ∀ ⦃φ : Formula 1 (n+1)⦄, Pr_sigma1_d φ → φ.FreeClosed →
    ∃ A g, M.mem A L ∧ M.mem g s.W ∧ M.MemberSubset A s.v ∧
      ∀ i, M.mem i s.v → ∀ ρ : Env (smdl_structure_l I (R := S) src.1.2.1) n, (∀ j, Rd_entry_d i (ρ.bound j).val (f j)) →
        (M.mem i A ↔ ∃ y, Formula.satisfies (ρ.push y) φ) ∧
        (M.mem i A → ∀ y : (smdl_structure_l I (R := S) src.1.2.1).Domain, Rd_entry_d i y.val g → Formula.satisfies (ρ.push y) φ)

end

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

section
variable {t : Dj_collapse_m k R η L a X N r Ξ} (src : Spred_d I c X R S) (s : Dj_site_m t)
local_alias "Src" => smdl_structure_l I (R := S) src.1.2.1

theoremₛ Dj_site_m.env_l {i} (iv : M.mem i s.v) {f : Fin n → M.Domain}
    (fw : ∀ j, M.mem (f j) s.W) : ∃ ρ : Env Src n, ∀ j, Rd_entry_d i (ρ.bound j).val (f j) := by
  have fn j := s.win.functions _ (fw j)
  obtain_dep ⟨e,rows⟩ := dj_point_coords_l fn iv
  exact ⟨⟨fun j => ⟨e j,((fn j).bound_l (rows j)).2⟩,fun _ => ⟨i,s.inside_l Z iv⟩⟩,rows⟩

end

variable {h : Dj_test_m k ω R η L a X Y N r} (t : Dj_target_m h)
local_alias "Src" => smdl_structure_l I (R := h.P) h.model.1.2.1

theoremₛ Dj_target_m.los_l : Dj_pred_los_d t.toDj_collapse_m h.model t.model := by
  constructor
  · intro s f y fw out
    obtain_dep ⟨q,qw,qr,const⟩ := t.constant_l Z s t.fixed
    let ρ : Env M 2 := ⟨Fin.cases y (fun _ => R),fun _ => R⟩
    have test := t.delta_l Z s (n := 2) (φ := .mem .newest (.bound 1)) (.mem ..) ⟨rfl,rfl⟩
      (Fin.cases f (fun _ => q)) (Fin.cases fw (fun _ => qw)) ρ (Fin.cases out (fun _ => qr))
    refine (s.win.inter_l Z (s.win.principal_l Z s.coord) test).mono_l ?_
    intro i hit x ix
    exact hit.2 (Fin.cases x (fun _ => R)) (Fin.cases ix (fun _ => const i hit.1))
  intro s n f fw φ pr cl
  obtain_dep ⟨p,px,run⟩ := h.terms_l Z f fun j => ((s.win.pool _).mp (fw j)).2
  obtain_dep ⟨q,z,qx,zx,ask⟩ := h.grade.select_l Z h.omega h.ordinal h.level
    (ja_value_closed_l K h.ordinal h.level) (ra_order_coherence_l K h.index h.order).2.1 h.model p px pr cl
  obtain_dep ⟨g,gw,val⟩ := h.realize_l Z s.low s.win.pool zx
  let T := h.T
  let v := s.v
  obtainₛ W,cut := ⟪i ∈ v | Ra_pos_d(X,T,q,i)⟫
  have fn := s.win.functions _ gw
  refine ⟨W,g,h.degree.low_l h.next.predecessor_mem h.grade s.low ⟨q,qx,cut⟩,gw,
    fun i iw => ((cut i).mp iw).1,?_⟩
  intro i iv ρ args
  obtain ⟨yes,wit⟩ := ask i (s.inside_l Z iv) ρ (run i (fun j => (ρ.bound j).val) args)
  have eq := ((cut i).trans (and_iff_right iv)).trans yes
  refine ⟨eq,fun iw y iy => ?_⟩
  obtain_dep ⟨x,zx,hit⟩ := wit (eq.mp iw)
  have ex : x = y := Subtype.ext ((fn0_function_l k fn).1.2 i x.val y.val ((val i iv _).mpr zx) iy)
  exact ex ▸ hit

end YesMetaZFC.SetTheory.InnerModel
