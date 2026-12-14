import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverFactor
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CriticalTruth
import YesMetaZFC.Model.SetTheory.Embedding.FiniteSupport
import YesMetaZFC.Model.SetTheory.Embedding.Range

/-! # 将反例壳的嵌入限制到指定集合

先为目标备好一个公式容器、赋值域和真值表。取壳后这三个集合都有原像，
第一项逐点固定，后两项仅需搬运。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ B j R Y X c d S T : M.Domain} {Φ : List Lr_formula}
  (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
include hw

def Dj_chart_d (p : M.Models KP) (ω μ Y R : M.Domain) : Prop :=
  ∃ P L G A K U d S, M.IsCartesianProduct (kp_pair_l p) P ω ω ∧ M.IsCartesianProduct (kp_pair_l p) L ω P ∧
    Scode_d (kp_pair_l p) ω G ∧ M.TransitiveSet A ∧ M.CardinalLessOrEqual (kp_pair_l p) A μ ∧
    M.mem ω A ∧ M.mem L A ∧ M.mem G A ∧ Smem_d (kp_pair_l p) d Y S ∧ Sft_truth_d p ω Y S L G K U ∧
    M.mem A R ∧ M.mem K R ∧ M.mem U R

theoremₛ dj_chart_reserve_l (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
    (ne : ∃ y, M.mem y Y) (extra : M.CardinalLessOrEqual I R μ) :
    ∃ E, M.CardinalLessOrEqual I E μ ∧ M.MemberSubset R E ∧ Dj_chart_d k ω μ Y E := by
  obtain_dep ⟨P, L, G, A, prod, ops, codes, tr, size, wa, la, ga⟩ := scode_container_l C hw inf hd
  obtain_dep ⟨d, S, m⟩ := smdl_membership_l I Z ne
  obtain_dep ⟨K, U, truth⟩ := sft_truth_exists_l Z hw Y S L codes
  obtainₛ E₁, add := ⟪R ∪ {A}⟫
  obtainₛ E₂, put := ⟪E₁ ∪ {K}⟫
  obtainₛ E, ins := ⟪E₂ ∪ {U}⟫
  have small := ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf extra add) put
  have sub x hx := (ins x).mpr (.inl ((put x).mpr (.inl hx)))
  exact ⟨E, ZF.infinite_insert_l I Z hw inf small ins, fun x hx => sub x ((add x).mpr (.inl hx)),
    P, L, G, A, K, U, d, S, prod, ops, codes, tr, size, wa, la, ga, m, truth, sub A ((add A).mpr (.inr rfl)),
    (ins K).mpr (.inl ((put K).mpr (.inr rfl))), (ins U).mpr (.inr rfl)⟩

variable (g : Dj_hull_map_d k ω μ δ κ B j Φ)
include g

private theoremₛ dj_edge_table_l (xy : Rd_entry_d X Y j) (src : Smem_d I c X T) (dst : Smem_d I d Y S) :
    Rd_entry_d T S j := by
  have m := g.toLr_map_d
  have xb := m.src_l xy
  have cl := rt_rd_closed_l m.trans m.ne_l (KPi.models_iff_l.mp m.native).1 k
  obtain_dep ⟨U, tu⟩ := m.value_l (cl .mem X X X xb xb xb T (dj_membership_l Z src))
  let ρ (x r : M.Domain) : Env M 2 := ⟨Fin.cases x (fun _ => r), fun _ => x⟩
  let φ := rd_graph_m .mem (.newest : Term 2) .newest .newest (.bound 1)
  have sat x r : Formula.satisfies (ρ x r) φ ↔ Rd_fun_d .mem x x x r := rd_graph_sat_l k ..
  have move := m.delta_l Z hw φ (rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl) (rd_graph_delta_l ..)
    (ρ X T) (ρ Y U) (Fin.cases xy (fun _ => tu))
  have eq := rd_fun_unique_l Z.1 ((sat Y U).mp (move.mp ((sat X T).mpr (dj_membership_l Z src))))
    (dj_membership_l Z dst)
  exact eq ▸ tu

theoremₛ Dj_chart_d.restrict_l (chart : Dj_chart_d k ω μ Y R) (hit : ∀ x, M.mem x R → ∃ a, Rd_entry_d a x j)
    (xy src dst) :
    ∃ f, M.IsRestrictionOf I f j X ∧ Smap_d I ω c d X Y f := by
  obtain_dep ⟨P, L, G, A, K, U, _, _, prod, ops, codes, tr, sm, wa, la, ca, m, truth, ar, kr, ur⟩ := chart
  obtain ⟨rfl, rfl⟩ := smem_unique_l I Z.1 dst m
  have fix := (g.fix_small_l C hw tr sm (hit A ar)).2
  obtain_dep ⟨J, jk⟩ := hit K kr
  obtain_dep ⟨V, vu⟩ := hit U ur
  have ts := dj_edge_table_l C hw g xy src dst
  have delta {n} {φ : Formula 1 n} (dp : φ.IsDelta0) (cp : φ.FreeClosed) :=
    g.toLr_map_d.delta_l Z hw φ cp dp
  have left := (sft_truth_transfer_l Z delta (fix ω wa) (fix L la) (fix G ca) xy ts jk vu).mpr truth
  obtain_dep ⟨_, _, _, _, _, _, _, _, map, _⟩ := g.graph
  exact sft_restriction_l Z delta hw map.1 g.trans tr wa fix src.1 dst.1 prod ops codes la ca xy ts jk vu left

def Dj_elementary_d (p : M.Models KP) (ω X Y j : M.Domain) : Prop :=
  ∃ c T d S f, Smem_d (kp_pair_l p) c X T ∧ Smem_d (kp_pair_l p) d Y S ∧
    M.IsRestrictionOf (kp_pair_l p) f j X ∧ Smap_d (kp_pair_l p) ω c d X Y f

theoremₛ Dj_chart_d.elementary_l (chart hit xy) (ne : ∃ x, M.mem x X) : Dj_elementary_d k ω X Y j := by
  obtain_dep ⟨c, T, src⟩ := smdl_membership_l I Z ne
  have keep := chart
  obtain_dep ⟨_, _, _, _, _, _, d, S, _, _, _, _, _, _, _, _, dst, _⟩ := keep
  obtain_dep ⟨f, res, elem⟩ := chart.restrict_l C hw g hit xy src dst
  exact ⟨c, T, d, S, f, src, dst, res, elem⟩

theoremₛ Dj_factor_d.elementary_l {N p f E} {Ψ}
    (h : Lr_map_d k ω N p Ψ) (q : Dj_factor_d k B j N p f)
    (left : Dj_elementary_d k ω X Y j) (right : Dj_elementary_d k ω E Y p)
    (xy) (ey : Rd_entry_d E Y p) :
    Dj_elementary_d k ω X E f := by
  obtain_dep ⟨c, U, d, S, u, src, dst, uj, gu⟩ := left
  obtain_dep ⟨e, V, _, _, v, mid, dst', vp, gv⟩ := right
  obtain ⟨rfl, rfl⟩ := smem_unique_l I Z.1 dst dst'
  have xb := g.toLr_map_d.src_l xy
  obtainₛ r, res := ⟪f ↾ X⟫ using I
  have fn := fn0_of_function_l k (res.isSetFunctionFromTo q.map.1 (g.trans X xb))
  have out : Fn0_d X E r := by
    apply fn.retarget_l
    intro x a xa
    obtain_dep ⟨y, _, xy'⟩ := gu.1.1.2.2 x (fn.bound_l xa).1
    obtain_dep ⟨z, az⟩ := h.value_l (fn.bound_l xa).2
    have eq := g.toLr_map_d.unique_l ((uj.2 x y).mp xy').2 (q.commute ((res.2 x a).mp xa).2 az)
    exact (h.mem_l Z hw az ey).mpr (eq ▸ gu.1.1.output_mem_of_pairMember xy')
  refine ⟨c, U, e, V, r, src, mid, res, smap_factor_l I Z gu gv (fn0_function_l k out) ?_⟩
  intro x a y xa ay
  exact (uj.2 x y).mpr ⟨(out.bound_l xa).1, q.commute ((res.2 x a).mp xa).2 ((vp.2 a y).mp ay).2⟩

end YesMetaZFC.SetTheory.InnerModel
