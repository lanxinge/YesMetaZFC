import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseGeneration
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseFamily
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseIntersection
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseRange

/-! # 普通代表足够时的覆盖矛盾

把首只遗漏鼠移动到临界点不低于 η 的第一站。在任意更高的正则迭代上，
若该站的低表可读，提升即小集共尾。可数交保证目标可迭代，故能在 K 中
覆盖 j[η]。因此第一站必已有一份 B 中缺失的低表。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A S s n d X U : M.Domain}
  {Φ : List Lr_formula}

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 只需传递源和序数、隶属的保持性。 -/
theoremₛ Ra_delta_map_d.ordinal_le_l {a b Y} (f : Ra_delta_map_d k X Y j)
    (tx : M.TransitiveSet X) (ab : Rd_entry_d a b j) (oa : M.IsOrdinal a) : M.MemberSubset a b := by
  let φ : UnarySchema 1 := ⟨closedₛ .imp (KP.ord0_m .newest) (.forallE
    (.imp (rd_entry0_m (.bound 1) .newest (.bound 2)) (Formula.subset (.bound 1) .newest)))⟩
  let ρ : Env M 1 := ⟨fun _ => j,fun _ => j⟩
  have read x : φ.denote ρ x ↔ M.IsOrdinal x → ∀ y, Rd_entry_d x y j → M.MemberSubset x y := by
    simp only [φ,schema_eval,Formula.satisfies_imp_iff,KP.ord0_sat_l k,
      Formula.satisfies_forall_iff,rd_entry0_sat_l Z.1,Formula.satisfies_subset_iff]
    rfl
  apply (read a).mp (ZF.mem_ind_l M Z I φ ρ ?_ a) oa b ab
  intro x ih
  apply (read x).mpr
  intro ox y xy z zx
  obtain_dep ⟨w,_,zw⟩ := f.inject.1.2.2 z (tx x (f.inject.1.input_mem_of_pairMember xy) z zx)
  have oy : M.IsOrdinal y := by transferₛ from ox via f.delta using [xy] reading KP.ord0_sat_l
  have wy : M.mem w y := by transferₛ from zx via f.delta using [zw,xy] reading Formula.satisfies_mem_iff
  exact ordinal_down_l k (ox.mem zx) oy ((read z).mp (ih z zx) (ox.mem zx) _ zw) wy

theoremₛ Dj_iterate_d.fixed_embedding_l {i b Y V} (run : Dj_iterate_d k d X U i b Y V)
    (sub : M.MemberSubset U X) :
    M.MemberSubset V Y ∧ ∃ g, Spred_s1_emb_d I X U Y V g ∧ ∀ x, M.mem x d → Rd_entry_d x x g := by
  obtain_dep ⟨α,L,Q,G,R,H,c,S,step,rec',tip⟩ := run
  have h := (dj_history0_iff_l k).mp rec'
  obtainₛ z,zero := ⟪∅[M]⟫
  obtain_dep ⟨a,P,root⟩ := h.root_at_l ⟨i,step.predecessor_mem⟩ zero
  have ord := h.diagram.order.ordinal
  have ia := step.predecessor_mem
  have za := ord.empty_mem_of_nonempty k ⟨i,ia⟩ zero
  obtain_dep ⟨f,leg⟩ := h.map_l za ia ((ord.compare_eq_l Z.1 za ia).imp_right fun t => t.resolve_right (zero i))
  have src := h.trace_model_l Z sub root
  have dst := h.trace_model_l Z sub tip
  have emb := (h.elementary_l Z).arrows z i f a X U P c Y V S leg root.2.2.1 tip.2.2.1 src.2 dst.2
  exact ⟨dst.2.2.1,f,⟨a,P,c,S,src.2,dst.2,emb⟩,fun x xd => h.fixed_l Z leg root.1 xd⟩

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (wm : M.mem ω μ) (reg : M.IsRegularCardinal I μ)
  (g : Dj_mouse_hull_d k ω μ δ κ τ η B j A S s Φ) (move : Dj_moved_d k ω η s n d X U)
include hw wm reg g move

/-- 不需要先证提升固定正则点，也不需要把整个目标层送进 K。 -/
theoremₛ Dj_mouse_hull_d.not_readable_l (known : Dj_readable_d η X B) : False := by
  have inf : M.IsInfiniteCardinal I ω μ :=
    ⟨reg.isCardinal,ZF.exists_inclusionInjection Z I (reg.isCardinal.1.transitive ω wm)⟩
  have m := g.toLr_map_d
  obtain_dep ⟨_,_,_,_,lt,_,_⟩ := g.slice
  have le := (m.limit_l Z hw g.image).mpr lt
  have me := le.1.transitive κ g.above μ g.lower
  have we := le.1.transitive μ me ω wm
  obtain_dep ⟨_,_,_,N,_,_,_,_,j₀,_⟩ := g.graph
  have delta : Ra_delta_map_d k B N j := ⟨j₀.1,fun {_ φ} a b => m.delta_l Z hw φ b a⟩
  have et := delta.ordinal_le_l Z g.trans g.image g.height
  obtainₛ _,inc := ⟪η ↪ B⟫ using I via (g.trans η (m.src_l g.image))
  obtain_dep ⟨_,size⟩ := g.size
  have em := ZF.exists_compositionInjection Z I inc size
  obtain_dep ⟨_,r,q,_,_,re,_,gen⟩ := move.generated_l Z hw le we g.first.1
  obtain ⟨it,sub⟩ := move.station.stage_l Z g.first.1.mouse_l
  -- 先迭代到大于 τ 和载体大小的共同正则点。
  obtain_dep ⟨θ,H,F,tt,wt,rt,hered,club,xh⟩ := dj_club_above_l C hw lt.1 X
  obtain_dep ⟨ν,nt,small⟩ := ZF.hmem_size_l I Z ((hered X).mp xh)
  obtain_dep ⟨Y,V,run,it',cut,_⟩ := it.regular_iterate_l C hw rt wt nt small club
  have low := fun x (xe : M.mem x η) => rt.isCardinal.1.transitive τ tt x (et x xe)
  obtain_dep ⟨vy,f,⟨a,R,c,P,sx,sy,left⟩,fix⟩ := run.fixed_embedding_l Z sub
  obtain_dep ⟨T,h,tr,map,co,bound,agree⟩ := g.ordinary_l C hw wm reg move run low known
  -- 由小值域上的公共点得到目标测度的可数交。
  have st := it'.stage_l Z
  obtain_dep ⟨α,oa,ly⟩ := st.level
  obtain_dep ⟨W,sub',lev,⟨_,_,b,Q,sy',dst,right⟩,fin⟩ :=
    map.active_l Z oa ly tr co hw ⟨θ,st.index⟩ vy
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 sy sy'
  obtain_dep ⟨e,_,θe⟩ := map.inject.1.2.2 θ st.index
  have en := st.cofinal_l Z map fin θe co sub' lev
  have cc := bound.countable_l C hw inf (low μ me) wt rt club st cut em map fin θe sub'
  have final := en.countable_iterable_l C hw cc
  have te := map.ordinal_le_l Z (ja_value_trans_l K ly) θe st.ordinal τ tt
  -- 复合图在 η 以下就是原来的逆坍塌。
  obtain_dep ⟨u,emb,read⟩ := spred_s1_comp_l I Z left right
  apply g.large
  refine g.toDj_lift_d.mouse_cover_l C hw inf (it.stage_l Z) gen re final te
    ⟨a,R,b,Q,sx,dst,emb⟩ ?_
  intro x y xe xy
  have xx := fix x (move.above x xe)
  exact (read x y).mpr ⟨left.inject.1.input_mem_of_pairMember xx,x,xx,agree xe xy⟩

end YesMetaZFC.SetTheory.InnerModel
