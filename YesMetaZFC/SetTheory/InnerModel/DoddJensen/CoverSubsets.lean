import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverEmbedding

/-! # 逆坍塌固定运算值并保存有界子集族
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} {ω B j : M.Domain} {Φ : List Lr_formula}
  (Z : M.Models ZF) (hw : M.IsOmega ω)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

namespace InnerModel
variable (e : Extensional M) in
set_predicate Dj_subsets_d / dj_subsets_m (A S P) in M using e :=
  ⟪P ⊆ A ∧ ∀ x ∈ A, x ∈ P ↔ x ⊆ S⟫

theoremₛ dj_subsets_iff_l {A S P} :
    Dj_subsets_d A S P ↔ ∀ x, M.mem x P ↔ M.mem x A ∧ M.MemberSubset x S :=
  ⟨fun h x => ⟨fun xp => ⟨h.1 x xp, (h.2 x (h.1 x xp)).mp xp⟩, fun e => (h.2 x e.1).mpr e.2⟩,
    fun h => ⟨fun x xp => ((h x).mp xp).1, fun x xa => (h x).trans (and_iff_right xa)⟩⟩

theoremₛ dj_subsets_delta_l {n} (A S P : Term n) : (dj_subsets_m A S P).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (.atom ..)))

end InnerModel

namespace Lr_map_d
variable (m : Lr_map_d k ω B j Φ)
local_alias "N" => rt_model_l B m.ne_l
local_alias "l" => (KPi.models_iff_l.mp m.native).1
include hw m

theoremₛ fixed_rud_l {r} {a b c x}
    (aa : Rd_entry_d a a j) (bb : Rd_entry_d b b j) (cc : Rd_entry_d c c j) (val : Rd_fun_d r a b c x) :
    Rd_entry_d x x j := by
  let u : N.Domain := ⟨a, m.src_l aa⟩
  let v : N.Domain := ⟨b, m.src_l bb⟩
  let w : N.Domain := ⟨c, m.src_l cc⟩
  obtain_dep ⟨z, f⟩ := rd_fun_exists_l l r u v w
  let φ := rd_graph_m r (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3)
  let ρ : Env N 4 := ⟨fun i => [u,v,w,z].get i, fun _ => u⟩
  let η (y : M.Domain) : Env M 4 := ⟨fun i => [a,b,c,y].get i, fun _ => a⟩
  have read y : Formula.satisfies (η y) φ ↔ Rd_fun_d r a b c y := rd_graph_sat_l k ..
  have loc : Formula.satisfies ρ φ := (rd_graph_sat_l l ρ r (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr f
  have abs := delta0_image_l (M := N) (N := M) Subtype.val (fun _ _ h => Subtype.ext h)
    (rt_model_full_l m.trans m.ne_l) (φ := φ) (rd_graph_delta_l ..) ρ
  have out : Formula.satisfies (η z.val) φ := (Formula.closed_env_l φ (rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl)
    (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))).mp (abs.mp loc)
  obtain_dep ⟨y, zy⟩ := m.value_l z.property
  have xy := m.delta_l Z hw φ (rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl) (rd_graph_delta_l ..) (η z.val) (η y)
    (Fin.cases aa (Fin.cases bb (Fin.cases cc (Fin.cases zy (fun i => i.elim0)))))
  have zx := rd_fun_unique_l Z.1 ((read z.val).mp out) val
  have yx := rd_fun_unique_l Z.1 ((read y).mp (xy.mp out)) val
  rw [zx, yx] at zy
  exact zy

theoremₛ subsets_l {A T S R} (at' : Rd_entry_d A T j) (sr : Rd_entry_d S R j) :
    ∃ P Q, Rd_entry_d P Q j ∧ Dj_subsets_d A S P ∧ Dj_subsets_d T R Q := by
  let a : N.Domain := ⟨A, m.src_l at'⟩
  let s : N.Domain := ⟨S, m.src_l sr⟩
  obtainₛ p, sep := ⟪x ∈ a | x ⊆ s⟫ via₀ l
  have local' : Dj_subsets_d A S p.val := by
    apply dj_subsets_iff_l.mpr
    intro x
    constructor
    · intro xp
      let y : N.Domain := ⟨x, m.trans _ p.property _ xp⟩
      obtain ⟨ya, h⟩ := (sep y).mp xp
      exact ⟨ya, fun i ix => h ⟨i, m.trans x y.property _ ix⟩ ix⟩
    · rintro ⟨xa, sub⟩
      let y : N.Domain := ⟨x, m.trans _ a.property _ xa⟩
      exact (sep y).mpr ⟨xa, fun i hi => sub i.val hi⟩
  obtain_dep ⟨Q, pq⟩ := m.value_l p.property
  let φ := dj_subsets_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  let ρ (a b c : M.Domain) : Env M 3 := ⟨fun i => [a,b,c].get i, fun _ => a⟩
  have sat a b c : Formula.satisfies (ρ a b c) φ ↔ Dj_subsets_d a b c := dj_subsets_sat_l ..
  have eq := m.delta_l Z hw φ (dj_subsets_m_freeClosed _ _ _ rfl rfl rfl) (dj_subsets_delta_l ..)
    (ρ A S p.val) (ρ T R Q) (Fin.cases at' (Fin.cases sr (Fin.cases pq (fun i => i.elim0))))
  exact ⟨p.val, Q, pq, local', (sat T R Q).mp (eq.mp ((sat A S p.val).mpr local'))⟩

end Lr_map_d

end YesMetaZFC.SetTheory
