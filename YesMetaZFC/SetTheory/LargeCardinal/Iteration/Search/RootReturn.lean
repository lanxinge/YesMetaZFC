import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.RootLabels
import YesMetaZFC.SetTheory.InnerModel.Order.Selection

/-! # 分支尚未判定唯一时收回整张起点图

删点核同时给出所有外部解可以用到的标记。只投影到指定生成源，
就得到一张单值图，且这张图属于原坍塌。其他节点的标记仍可多值。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ u' v' w' E E' B B' C J L Q s T c' : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {N₀ R₀ B₀ B₁ L₁ π₀ F₀ σ₀ L₀ D₁ j₁ σ₁ J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

open Descriptive
variable {O K D₁' H₁ r₂ P₁ D₁ V₁ X₁ Y₁ : M.Domain}
variable {Φ : List Lr_formula}

private set_predicate Itp_selected_d / itp_selected_m (A V Y i R w) in M :=
  ⟪∃ x ∈ V, ∃ y ∈ Y, ∃ u ∈ A, kpair0_sat_l(w,x,y) ∧ kpair0_sat_l(u,i,x) ∧ rd_entry0_sat_l(u,y,R)⟫

private theoremₛ itp_selected_delta_l {n} (A V Y i R w : Term n) :
    (itp_selected_m A V Y i R w).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..)))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (diag : Itb_tail_d I α T J O G) (maps : Itp_maps_d k J O G P)
    (target : Ra_level_d Q Y) (qy : M.MemberSubset Q Y) (tr : M.TransitiveSet E)
    (gen : Ra_generated_d k ω D V E a)
    (fix : ∀ ⦃j h⦄, M.mem j J → It_map_d G i j h → ∀ x, M.mem x E → Rd_entry_d x x h)
include hw diag maps target qy tr gen fix
variable (ij : M.mem i J) (src : Itp_node_d O P i V D) (av : M.mem a V) (by' : M.mem b Y)
    (tag : KPair_d M s i a) (mark : Rd_entry_d s b H)
include ij src av by' tag mark
variable (tn : M.TransitiveSet N) (ne : Nonempty {x // M.mem x N})
    (l : (rt_model_l N ne).Models KP) (solve : Lr_choices_d N)
    (al : M.mem α N) (nt : M.mem T N) (jn : M.mem J N) (on : M.mem O N) (gn : M.mem G N)
    (yn : M.mem Y N) (pa : M.mem P N) (qn : M.mem Q N) (hn : M.mem H N)
include tn l solve al nt jn on gn yn pa qn hn

theoremₛ Itb_match_d.return_root_l (names : It_tag_d J O A p t) (ans : Itb_match_d α T J O G A Y P Q A H B) :
    ∃ g, M.mem g N ∧ Spred_s1_emb_d I V D Y Q g ∧ Rd_entry_d a b g ∧
      ∀ B', Itb_match_d α T J O G A Y P Q A H B' → M.mem i B' ∧
        Itp_last_d T J O G A Y P Q H B' i V D g := by
  obtain_dep ⟨A',p',h,t',E',R,an,pn,en,rn,rows,tab⟩ := itb_local_l k tn ne l jn on gn
  obtain rfl := Z.1.eq_of_same_members A A' fun x => (names.nodes x).trans (rows.tags.nodes x).symm
  obtain_dep ⟨g,emb,ab,all⟩ := ans.common_l Z hw diag maps target qy tr gen fix rows ij src av by' tag mark
  have last := (all B ans).2
  have cl := rt_rd_closed_l tn ne l k
  obtain_dep ⟨V',vn',ys⟩ := rd_insert_closed_l k cl yn yn
  obtain_dep ⟨W,wn,vs⟩ := rd_insert_closed_l k cl vn' vn'
  obtain_dep ⟨G',inside,points⟩ := itb_possible_l k tn ne l an wn al nt pn en rn yn vn' pa qn an hn
    (rows.tags.projection.mono_target_l diag.sub) solve
  obtain_dep ⟨X,D',g',trace,part⟩ := ans.answer_l k rows tab
  have ty := target.elim fun _ w => ja_value_trans_l (ZF.models_kpi_l Z) w.2
  obtain_dep ⟨f,m,_⟩ := part.marks_l k trace ys vs diag.tree (rows.tags.projection.mono_target_l diag.sub) ty
  have yv : M.MemberSubset Y V' := fun _ h => (ys _).mpr (.inl h)
  have test {x u} (xv : M.mem x V) (ux : KPair_d M u i x) (y : M.Domain) :
      Rd_entry_d u y G' ↔ Rd_entry_d x y g := by
    refine (points u y).trans ⟨?_,fun xy => ⟨f,m,?_⟩⟩
    · rintro ⟨f',m',uy⟩
      exact (m'.root_l Z hw diag maps target qy tr gen fix ij src av by' tag mark rows tab yv last ab xv ux y).mp uy
    · exact (m.root_l Z hw diag maps target qy tr gen fix ij src av by' tag mark rows tab yv last ab xv ux y).mpr xy
  have vn : M.mem V N := by
    obtain_dep ⟨c,ic⟩ := (diag.links.model_domain i).mp (diag.sub i ij)
    obtain_dep ⟨Z₀,S,sm⟩ := diag.links.models i c ic
    obtain_dep ⟨D₀,fn⟩ := it_model_family_l k diag.links.model_function diag.links.model_domain
    have eq := Z.1.eq_of_same_members V Z₀ fun x => (src.domain x).trans (ep_at_read_l fn ic sm.1)
    exact eq.symm ▸ (po_pair_bound_l tn (rd_entry_transitive_l tn on ic).2 sm.1).1
  obtain_dep ⟨U,un,prod⟩ := ja_prod_l k cl vn yn
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ itp_selected_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ itp_selected_delta_l .. }
  let ρ : Env M 5 := ⟨fun j => [A,V,Y,i,G'].get j,fun _ => V⟩
  have sat w : φ.denote ρ w ↔ Itp_selected_d A V Y i G' w := readₛ itp_selected_sat_l (hE := Z.1) ..
  obtain_dep ⟨g₀,gn',read⟩ := rt_delta_sep_l tn ne l φ ρ
    (Fin.cases an (Fin.cases vn (Fin.cases yn (Fin.cases (tn _ jn _ ij)
      (Fin.cases inside (fun i => i.elim0)))))) un
  have eq : g = g₀ := by
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,leg⟩ := last
    apply Z.1.eq_of_same_members g g₀
    intro w
    refine Iff.trans ?_ (read w).symm
    constructor
    · intro wg
      obtain_dep ⟨x,xv,y,yy,key⟩ := leg.graph.1 _ wg
      obtain_dep ⟨u,ux⟩ := I.total i x
      have ua := (names.nodes u).mpr ⟨i,x,ij,ux,(src.domain x).mp xv⟩
      exact ⟨(prod _).mpr ⟨x,xv,y,yy,key⟩,(sat w).mpr ⟨x,xv,y,yy,u,ua,key,ux,
        (test xv ux y).mpr ⟨w,key,wg⟩⟩⟩
    · rintro ⟨_,ok⟩
      obtain_dep ⟨x,xv,y,_,u,_,key,ux,uy⟩ := (sat w).mp ok
      obtain_dep ⟨w',key',wg⟩ := (test xv ux y).mp uy
      exact I.unique key' key ▸ wg
  exact ⟨g,eq.symm ▸ gn',emb,ab,all⟩

end YesMetaZFC.SetTheory.LargeCardinal
