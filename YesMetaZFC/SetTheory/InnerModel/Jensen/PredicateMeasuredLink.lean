import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProgramLink
import YesMetaZFC.SetTheory.Ideal.ClubAgreement

/-! # 在共同不动点上比较测度量词

对每个固定的输入，把两个测试纤维都截到 θ。它们在给定 club 上相同，
从而有相同的滤子真值。读回的低序数只需彼此对应，无须逐点固定。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A α X γ L c R B β Y δ P d S U j n G H F T : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {C D E θ m Q V J K' O I' g x y z w p q u v : M.Domain}
open Ideal

theoremₛ ra_fiber_l {W} {P : M.Domain → Prop} (e : Extensional M)
    (read : ∀ i, M.mem i W ↔ M.mem i θ ∧ P i) :
    (∃ V, M.mem V D ∧ ∀ i, M.mem i V ↔ M.mem i θ ∧ P i) ↔ M.mem W D := by
  refine ⟨?_,fun wd => ⟨W,wd,read⟩⟩
  rintro ⟨V,vd,r⟩
  exact e.eq_of_same_members V W (fun i => (r i).trans (read i).symm) ▸ vd

namespace Spred_s0map_d
variable (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S)
  (f : Spred_s0map_d I c R d S j sx.1 sy.1) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
include sx sy f tx ty

variable (cx : Rd_closed_d X) (cu : Rd_closed_d U)
    (hf : Fn0_d X X F) (hg : Fn0_d Y Y G) (link : Ra_link_d j U F G)
include cx cu hf hg link

theoremₛ test_link_l {i} (xy : Rd_entry_d x y j) (yu : M.mem y U)
    (ii : Rd_entry_d i i j) (iu : M.mem i U) :
    (Ra_pos_d X F x i ↔ Ra_pos_d Y G y i) ∧
      ∀ z w, Rd_entry_d z w j → (Ra_section_d X F x i z ↔ Ra_section_d Y G y i w) := by
  obtain_dep ⟨p,px,xi⟩ := cx.pair_l k (f.inject.1.input_mem_of_pairMember xy)
    (f.inject.1.input_mem_of_pairMember ii)
  obtain_dep ⟨q,qy,pq⟩ := f.inject.1.2.2 p px
  have yi := (f.kpair_l k sx sy tx ty xy ii pq).mp xi
  have qu := cu .opair y i y yu iu yu q (rd_opair_value_l Z.1 yi)
  obtain_dep ⟨a,_,pa⟩ := hf.2.1 p px
  obtain_dep ⟨b,_,qb⟩ := hg.2.1 q qy
  have ab := link p q a b pq qu pa qb
  refine ⟨(Ra_pos_d.read_l tx (fn0_function_l k hf) xi pa).trans
    ((f.nonempty_l k sx sy tx ty ab).trans (Ra_pos_d.read_l ty (fn0_function_l k hg) yi qb).symm),?_⟩
  intro z w zw
  rw [Ra_section_d.read_l k hf xi pa,Ra_section_d.read_l k hg yi qb]
  exact ⟨fun e => f.inject.1.1.2 a w b (e ▸ zw) ab,fun e => f.inject.2 z a b (e ▸ zw) ab⟩

variable (hw : M.IsOmega ω) (wt : M.mem ω θ) (reg : M.IsRegularCardinal I θ)
    (filter : Oc_club_filter_d θ D) (club : Oc_club_d θ E)
    (fix : ∀ i, M.mem i E → Rd_entry_d i i j) (eu : M.MemberSubset E U)
include hw wt reg filter club fix eu

theoremₛ quant_iff_l (xy : Rd_entry_d x y j) (yu : M.mem y U) :
    Ra_quant_d θ D X F x ↔ Ra_quant_d θ D Y G y := by
  obtainₛ R,a := ⟪i ∈ θ | Ra_pos_d(X,F,x,i)⟫
  obtainₛ S,b := ⟪i ∈ θ | Ra_pos_d(Y,G,y,i)⟫
  refine (ra_fiber_l (D := D) Z.1 a).trans (Iff.trans ?_ (ra_fiber_l Z.1 b).symm)
  apply filter.agree_l I Z hw wt reg club
  · exact iff_of_true (fun i h => ((a i).mp h).1) (fun i h => ((b i).mp h).1)
  intro i ie
  rw [a,b]
  exact and_congr Iff.rfl (f.test_link_l Z sx sy tx ty cx cu hf hg link xy yu (fix i ie) (eu i ie)).1

theoremₛ return_iff_l (tt : Rd_entry_d θ θ j)
    (xy : Rd_entry_d x y j) (yu : M.mem y U) (zw : Rd_entry_d z w j) :
    Ra_return_d θ D X F x z ↔ Ra_return_d θ D Y G y w := by
  obtainₛ R,a := ⟪i ∈ θ | Ra_section_d(X,F,x,i,z)⟫
  obtainₛ S,b := ⟪i ∈ θ | Ra_section_d(Y,G,y,i,w)⟫
  refine and_congr (f.mem_l k sx sy zw tt) ((ra_fiber_l (D := D) Z.1 a).trans
    (Iff.trans ?_ (ra_fiber_l Z.1 b).symm))
  apply filter.agree_l I Z hw wt reg club
  · exact iff_of_true (fun i h => ((a i).mp h).1) (fun i h => ((b i).mp h).1)
  intro i ie
  rw [a,b]
  exact and_congr Iff.rfl ((f.test_link_l Z sx sy tx ty cx cu hf hg link xy yu
    (fix i ie) (eu i ie)).2 z w zw)

variable (ran : ∀ y, M.mem y U → ∃ x, Rd_entry_d x y j)
    (keep : ∀ y, M.mem y U → ∀ z, Rd_entry_d y z T → M.mem z U)
include ran keep

theoremₛ quant_link_l (src : Ra_qgraph_d θ D X F H) (dst : Ra_qgraph_d θ D Y G T) :
    Ra_link_d j U H T := by
  intro x y u v xy yu xu yv
  have agree := f.quant_iff_l Z sx sy tx ty cx cu hf hg link hw wt reg filter club fix eu xy yu
  apply f.answer_link_l Z sx sy tx ty cu ran (src.1.bound_l xu).2 (keep y yu v yv)
    (D := fun a => a = x ∧ Ra_quant_d θ D X F x) (E := fun b => b = y ∧ Ra_quant_d θ D Y G y)
    (src.2 x u xu) (dst.2 y v yv)
    (fun _ _ _ _ a b => a.1.trans b.1.symm) (fun _ _ _ _ a b => a.1.trans b.1.symm)
  · rintro z w zw ⟨rfl,h⟩
    exact ⟨f.inject.2 _ _ _ zw xy,agree.mpr h⟩
  · exact fun _ _ h => ⟨y,f.inject.1.output_mem_of_pairMember xy,rfl,agree.mp h.2⟩

theoremₛ return_link_l (tt : Rd_entry_d θ θ j)
    (src : Ra_rgraph_d θ D X F H) (dst : Ra_rgraph_d θ D Y G T) : Ra_link_d j U H T := by
  intro x y u v xy yu xu yv
  have agree {z w} (zw : Rd_entry_d z w j) :=
    f.return_iff_l Z sx sy tx ty cx cu hf hg link hw wt reg filter club fix eu tt xy yu zw
  have meet := filter.meet_l I Z hw wt reg
  apply f.answer_link_l Z sx sy tx ty cu ran (src.1.bound_l xu).2 (keep y yu v yv)
    (D := Ra_return_d θ D X F x) (E := Ra_return_d θ D Y G y) (src.2 x u xu) (dst.2 y v yv)
    (fun _ _ _ _ => Ra_return_d.unique_l k meet hf) (fun _ _ _ _ => Ra_return_d.unique_l k meet hg)
    (fun _ _ zw => (agree zw).mpr)
  intro z zx ret
  obtain_dep ⟨w,wy,zw⟩ := f.inject.1.2.2 z zx
  exact ⟨w,wy,(agree zw).mp ret⟩

end Spred_s0map_d
end YesMetaZFC.SetTheory.InnerModel
