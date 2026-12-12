import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLimitIndex
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTraceDelta

/-! # 极限公式见证的同阶段运输

下推量词时，先将极限见证放进某个后续阶段，再把原参数沿过渡图移过去。
上推量词时只需用原投影。两方向都读取同一个交换的集合图。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

structure Dj_lim_node_m (I : kpair_convention_l.Interpretation M) (Q P : M.Domain) where
  index : M.Domain
  code : M.Domain
  carrier : M.Domain
  pred : M.Domain
  rel : M.Domain
  map : M.Domain
  code_in : Rd_entry_d index code Q
  map_in : Rd_entry_d index map P
  stage : Spred_d I code carrier pred rel

namespace Dj_lim_node_m
variable {I : kpair_convention_l.Interpretation M} {Q P : M.Domain}

abbrev env_m (s : Dj_lim_node_m I Q P) (n : Nat) :=
  Env (smdl_structure_l I (R := s.rel) s.stage.1.2.1) n

end Dj_lim_node_m

structure Dj_lim_access_d (I : kpair_convention_l.Interpretation M) (Q G P Y V : M.Domain) : Prop where
  inject : ∀ s : Dj_lim_node_m I Q P, M.IsSetInjectionFromTo I s.map s.carrier Y
  atoms : ∀ (s : Dj_lim_node_m I Q P) x y u v, M.PairMember I x u s.map → M.PairMember I y v s.map →
    (M.mem x y ↔ M.mem u v) ∧ (M.mem x s.pred ↔ M.mem u V)
  lift : ∀ (s : Dj_lim_node_m I Q P) y, M.mem y Y →
    ∃ (t : Dj_lim_node_m I Q P) (g x : M.Domain), It_map_d G s.index t.index g ∧
      M.IsSetInjectionFromTo I g s.carrier t.carrier ∧
      (∀ a b z, M.PairMember I a b g → M.PairMember I b z t.map → M.PairMember I a z s.map) ∧ M.PairMember I x y t.map

/-- 固定一个带谓词公式，逐环境读取箭头的保持与反射。 -/
def Pr_map_d (I : kpair_convention_l.Interpretation M) {c X R d Y S : M.Domain}
    (sx : Smdl_d I c X R) (sy : Smdl_d I d Y S) (g : M.Domain) {n} (p : Formula 1 n) : Prop :=
  ∀ (ρ : Env (smdl_structure_l I (R := R) sx.2.1) n)
    (η : Env (smdl_structure_l I (R := S) sy.2.1) n),
    (∀ i, M.PairMember I (ρ.bound i).val (η.bound i).val g) →
      (Formula.satisfies ρ p ↔ Formula.satisfies η p)

def Dj_lim_transport_d (I : kpair_convention_l.Interpretation M) (Q G P : M.Domain) {n}
    (p : Formula 1 n) : Prop :=
  ∀ (s t : Dj_lim_node_m I Q P) g, It_map_d G s.index t.index g → Pr_map_d I s.stage.1 t.stage.1 g p

abbrev Dj_lim_s1transport_d (I : kpair_convention_l.Interpretation M) (Q G P : M.Domain) :=
  ∀ {n} (p : Formula 1 n), p.FreeClosed → Pr_sigma1_d p → Dj_lim_transport_d I Q G P p

/-- 实际极限提供量词运输所需的阶段、过渡映射及见证。 -/
theorem dj_lim_access_l (Z : M.Models ZF) {α L Q G A p H R q C S E Y F V P : M.Domain}
    (h : It_rel_diagram_d (kp_pair_l (ZF.modelsKP Z)) α L Q G)
    (sys : It_system_d α L Q G A p H R) (lim : Di_limit_d A p H R q C S)
    (mem : Di_mem_d C S E) (iso : Wc_iso_d C E Y F) (mark : Di_mark_d S Y F V)
    (cone : Dj_lim_cone_d (kp_pair_l (ZF.modelsKP Z)) α Q G q F Y P)
    (stages : ∀ i c X W, Rd_entry_d i c Q → Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X W →
      ∃ U, Spred_d (kp_pair_l (ZF.modelsKP Z)) c X U W) :
    Dj_lim_access_d (kp_pair_l (ZF.modelsKP Z)) Q G P Y V := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨D, hq⟩ := it_model_family_l k h.model_function h.model_domain
  have proj (s : Dj_lim_node_m I Q P) := cone.projection s.index s.map s.code s.carrier s.rel s.map_in s.code_in s.stage.1
  refine ⟨fun s => (proj s).1, fun s x y u v xu yv => ?_, ?_⟩
  · exact dj_lim_atom_l k sys lim mem iso mark hq s.code_in s.stage
      (((proj s).2 x u).mp xu).2 (((proj s).2 y v).mp yv).2
  · intro s y hy
    obtain_dep ⟨j, c, X, W, sj, jc, stage, x, rx⟩ := dj_lim_common_l k sys lim iso hq
      ((cone.domain s.index).mpr ⟨s.map, s.map_in⟩) h.models (fun _ : Fin 1 => y) (fun _ => hy)
    obtain_dep ⟨r, pair, hr⟩ := sj
    obtain_dep ⟨g, rg⟩ := (h.map_domain r).mp hr
    have sg : It_map_d G s.index j g := ⟨r, pair, rg⟩
    obtain_dep ⟨U, pred⟩ := stages j c X W jc stage
    obtain_dep ⟨f, jf⟩ := (cone.domain j).mp (hq.bound_l jc).1
    let t : Dj_lim_node_m I Q P := ⟨j, c, X, U, W, f, jc, jf, pred⟩
    have inj := (h.relation s.index j g s.code s.carrier s.rel c X W sg s.code_in jc s.stage.1 stage).1
    exact ⟨t, g, x 0, sg, inj, cone.commute s.index j g s.map f sg s.map_in jf,
      ((proj t).2 (x 0) y).mpr (rx 0)⟩

/-- 有限组极限参数可在一个阶段上同时读取。 -/
theorem dj_lim_params_l {I : kpair_convention_l.Interpretation M} {Q G P Y V : M.Domain}
    (h : Dj_lim_access_d I Q G P Y V) (root : Dj_lim_node_m I Q P)
    {n} (y : Fin n → {z // M.mem z Y}) :
    ∃ (s : Dj_lim_node_m I Q P) (x : Fin n → {z // M.mem z s.carrier}),
      ∀ i, M.PairMember I (x i).val (y i).val s.map := by
  induction n with
  | zero => exact ⟨root, Fin.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨s, x, read⟩ := ih (fun i => y i.succ)
    obtain_dep ⟨t, g, z, _, inj, comm, hz⟩ := h.lift s (y 0).val (y 0).property
    have ex i := inj.1.2.2 (x i).val (x i).property
    let w i : {z // M.mem z t.carrier} := ⟨Classical.choose (ex i), (Classical.choose_spec (ex i)).1⟩
    refine ⟨t, Fin.cases ⟨z, (h.inject t).1.input_mem_of_pairMember hz⟩ w, Fin.cases hz (fun i => ?_)⟩
    obtain_dep ⟨v, _, hv⟩ := (h.inject t).1.2.2 (w i).val (w i).property
    have e := (h.inject s).1.1.2 _ _ _ (comm _ _ _ (Classical.choose_spec (ex i)).2 hv) (read i)
    exact e ▸ hv

variable {I : kpair_convention_l.Interpretation M} {Q G P Y V d W : M.Domain}
variable (dst : Spred_d I d Y V W)

def Dj_lim_read_d {n} (φ : Formula 1 n) : Prop :=
  ∀ (s : Dj_lim_node_m I Q P) (ρ : s.env_m n) (η : Env (smdl_structure_l I (R := W) dst.1.2.1) n),
    (∀ i, M.PairMember I (ρ.bound i).val (η.bound i).val s.map) → (Formula.satisfies ρ φ ↔ Formula.satisfies η φ)

variable (h : Dj_lim_access_d I Q G P Y V)
include h

private theorem dj_lim_env_l {n} (s : Dj_lim_node_m I Q P) (ρ : s.env_m n)
    (η : Env (smdl_structure_l I (R := W) dst.1.2.1) n)
    (rep : ∀ i, M.PairMember I (ρ.bound i).val (η.bound i).val s.map) (y : {z // M.mem z Y}) :
    ∃ (t : Dj_lim_node_m I Q P) (g : M.Domain) (x : {z // M.mem z t.carrier}) (σ : t.env_m n),
      It_map_d G s.index t.index g ∧
      (∀ i, M.PairMember I (ρ.bound i).val (σ.bound i).val g) ∧
      (∀ i, M.PairMember I (σ.bound i).val (η.bound i).val t.map) ∧ M.PairMember I x.val y.val t.map := by
  obtain_dep ⟨t, g, x, edge, inj, comm, xy⟩ := h.lift s y.val y.property
  have ex i := inj.1.2.2 (ρ.bound i).val (ρ.bound i).property
  let v i := Classical.choose (ex i)
  have lift i := Classical.choose_spec (ex i)
  have hx := (h.inject t).1.input_mem_of_pairMember xy
  let σ : t.env_m n := ⟨fun i => ⟨v i, (lift i).1⟩, fun _ => ⟨x, hx⟩⟩
  refine ⟨t, g, ⟨x, hx⟩, σ, edge, fun i => (lift i).2, ?_, xy⟩
  intro i
  obtain_dep ⟨z, _, hz⟩ := (h.inject t).1.2.2 (v i) (lift i).1
  have same := (h.inject s).1.1.2 _ _ _ (comm _ _ _ (lift i).2 hz) (rep i)
  exact same ▸ hz

theorem dj_lim_exists_l {n} {p : Formula 1 (n+1)} (dp : Dj_lim_read_d (Q := Q) (P := P) dst p)
    (move : Dj_lim_transport_d I Q G P (.existsE p)) :
    Dj_lim_read_d (Q := Q) (P := P) dst (.existsE p) := by
  intro s ρ η rep
  rw [Formula.satisfies_exists_iff, Formula.satisfies_exists_iff]
  constructor
  · rintro ⟨x, hx⟩
    obtain_dep ⟨y, hy, xy⟩ := (h.inject s).1.2.2 x.val x.property
    exact ⟨⟨y, hy⟩, (dp s (ρ.push x) (η.push ⟨y, hy⟩) (Fin.cases xy rep)).mp hx⟩
  · rintro ⟨y, hy⟩
    obtain_dep ⟨t, g, x, σ, edge, rσ, sη, xy⟩ := dj_lim_env_l dst h s ρ η rep y
    have hs := (dp t (σ.push x) (η.push y) (Fin.cases xy sη)).mpr hy
    exact (Formula.satisfies_exists_iff ..).mp
      ((move s t g edge ρ σ rσ).mpr ((Formula.satisfies_exists_iff ..).mpr ⟨x, hs⟩))

theorem dj_lim_forall_l {n} {p : Formula 1 (n+1)} (dp : Dj_lim_read_d (Q := Q) (P := P) dst p)
    (move : Dj_lim_transport_d I Q G P (.forallE p)) :
    Dj_lim_read_d (Q := Q) (P := P) dst (.forallE p) := by
  intro s ρ η rep
  rw [Formula.satisfies_forall_iff, Formula.satisfies_forall_iff]
  constructor
  · intro sat y
    obtain_dep ⟨t, g, x, σ, edge, rσ, sη, xy⟩ := dj_lim_env_l dst h s ρ η rep y
    have ht := (move s t g edge ρ σ rσ).mp ((Formula.satisfies_forall_iff ..).mpr sat)
    exact (dp t (σ.push x) (η.push y) (Fin.cases xy sη)).mp ((Formula.satisfies_forall_iff ..).mp ht x)
  · intro sat x
    obtain_dep ⟨y, hy, xy⟩ := (h.inject s).1.2.2 x.val x.property
    exact (dp s (ρ.push x) (η.push ⟨y, hy⟩) (Fin.cases xy rep)).mpr (sat ⟨y, hy⟩)

end YesMetaZFC.SetTheory.InnerModel
