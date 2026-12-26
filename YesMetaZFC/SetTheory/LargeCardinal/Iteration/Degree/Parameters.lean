import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.RecordedDegrees
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterFiniteImage

/-! # 无下降箭头识别坚实标准参数
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j P i x y a r A V n t h H D q p : M.Domain}
variable {u v α β m E B J T W G ρ τ θ h' p' q' K O l : M.Domain}

/-- 标准参数的两种识别条件。低级只需在界处排除参数包的理论，
末级由参数包本身的生成性给出对角矛盾。 -/
def Ild_parameter_d (l : M.Models KP) (ω m n θ D ρ p h : M.Domain)
    (sx : Spred_d (kp_pair_l l) c X A R) : Prop :=
  (M.mem n m ∧ (M.mem ρ θ → ¬ Rp_data_d D ρ p h)) ∨
    n = m ∧ ∃ q, KPair_d M q p h ∧ Rp_row_gen_d l ω θ n ρ sx q

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 高位表直接按像传递，缺失在低级由对象像反射，在末级由生成性反证。
这样对整条箭头只作一次最大不同位比较，不要求中间站已辨认标准参数。 -/
theoremₛ Ild_grade_d.standard_l (hw : M.IsOmega ω)
    (lx : Ra_level_d A X) (ly : Ra_level_d B Y)
    (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S)
    (hx : Ra_height_d θ X) (hy : Ra_height_d β Y) (wy : M.mem ω Y)
    (lev : Rth_level_d k ω c X θ n D ρ) (dst : Rth_level_d k ω e Y β n E τ)
    (emb : Spred_s1map_d I c R e S j sx.1 sy.1)
    (grade : Ild_grade_d k ω m n θ β j sx sy D ρ E τ)
    (hp : Rp_param_d k ω θ ρ p) (solid : Rp_solid_d D p h)
    (pp : Rd_entry_d p p' j) (hh : Rd_entry_d h h' j)
    (test : Ild_parameter_d k ω m n θ D ρ p h sx) :
    Rp_std_d k ω β E τ p' h' ∧ Rp_solid_d E p' h' := by
  haveₛ⟨_,oa,x⟩ := id lx
  haveₛ⟨_,ob,y⟩ := id ly
  have tx := ja_value_trans_l K x
  have ty := ja_value_trans_l K y
  have cx := (lx.closed_l K).1
  have map := emb.s0_l I
  have fn := map.inject.1
  have px := fn.input_mem_of_pairMember pp
  have ot := (hx.nonempty_limit_l Z oa x px).1
  have og := (hy.nonempty_limit_l Z ob y wy).1
  have part := map.solid_l Z hw sx sy tx ty cx ot lev hp.1 solid pp hh (E := E)
    (fun {_ _ _ _ _ _} _ ab pq tt => (grade.move _ _ ab).2 _ _ _ _ pq tt)
  haveₛ⟨q,qx,key⟩ := cx.pair_l k px (fn.input_mem_of_pairMember hh)
  chaseₛ [fn] at q as ⟨q',_,qq⟩
  have pair := (map.kpair_l k sx sy tx ty pp hh qq).mp key
  have facts : (Rd_entry_d ρ τ j ∨ Ra_image_union_d j ρ τ ∨ ρ = θ) ∧
      (M.mem τ β → ¬ Rp_data_d E τ p' h') := by
    rcases test with ⟨lt,miss⟩ | ⟨eq,r,tag,names⟩
    · have obj := grade.lower lt
      rcases obj.1 with rt | ⟨full,full'⟩
      · have inside := (hx _).mpr ⟨fn.input_mem_of_pairMember rt,lev.unfold_l.2.1.ordinal_l ot⟩
        refine ⟨.inl rt,?_⟩
        rintro _ ⟨u,V,tag',hit⟩
        obtain rfl := I.unique pair tag'
        haveₛ⟨W,line⟩ := obj.2 _ _ _ qq hit
        exact miss inside ⟨q,W,key,line⟩
      have eq := Z.1.eq_of_same_members ρ θ fun a => (full a).trans (hx a).symm
      exact ⟨.inr (.inr eq),fun tb => (KP.mem_irrefl_d k τ ((full' _).mpr ((hy _).mp tb))).elim⟩
    obtain rfl := I.unique key tag
    haveₛ⟨lim,img,send⟩ := grade.upper eq
    have step : Spred_s1_emb_d I X A Y B j := ⟨c,R,e,S,sx,sy,emb⟩
    have bound := ili_image_limit_l Z tx ty step (lev.bound_subset_l hx ot) lim img
    have gen := send _ _ qq names
    refine ⟨.inr (.inl img),?_⟩
    rintro _ ⟨v,V,tag',hit⟩
    obtain rfl := I.unique pair tag'
    exact gen.missing_l Z hw og sy ty (ly.closed_l K).1 hy dst bound V hit
  have param := map.param_l Z hw sx sy tx ty cx hx hy hp pp facts.1
  refine ⟨?_,part⟩
  rcases dst.unfold_l.2.1.1 with eq | ⟨tb,_⟩
  · have empty : Num_d 0 p' := fun i ip =>
      KP.mem_irrefl_d k i (param.2.2 _ ip _ (eq.symm ▸ param.2.1 _ ip))
    exact eq.symm ▸ rp_full_height_l Z hw empty
  exact part.standard_l Z hw ob y hy sy wy dst param tb (facts.2 tb)

/-- 从成功区间的任意站取出实际投影、目标理论行和标准参数。
高参数与附加参数都沿同一张投影图取值。 -/
theoremₛ Ili_result_d.parameters_l (tree : Ili_tree_d k ω α T O G P)
    (hw : M.IsOmega ω) (seg : Ili_interval_d T i t J)
    {dest : Ili_view_d k O P t Y B e S β}
    (result : Ili_result_d k ω J O G P i t m q Y B e S β dest)
    (rj : M.mem r J) (rt : M.mem r t) (src : Ili_view_d k O P r X A c R θ)
    (lev : Rth_level_d k ω c X θ n D ρ)
    (hp : Rp_param_d k ω θ ρ p) (solid : Rp_solid_d D p h)
    (px : M.mem p X) (hx : M.mem h X) (test : Ild_parameter_d k ω m n θ D ρ p h src.2.2.1) :
    ∃ j E τ p' h', It_map_d G r t j ∧ Rth_level_d k ω e Y β n E τ ∧
      Rd_entry_d p p' j ∧ Rd_entry_d h h' j ∧ Rp_std_d k ω β E τ p' h' ∧ Rp_solid_d E p' h' := by
  haveₛ⟨H,pre,sys,_,project,_⟩ := result
  have edge := ((seg _).mp rj).2
  haveₛ⟨ra,ta⟩ := tree.graph.order.bound _ _ edge
  haveₛ⟨j,rj'⟩ := tree.graph.map_l Z edge
  haveₛ⟨_,ly,wy,ob⟩ := tree.data_l Z ta dest
  haveₛ⟨E,τ,dst⟩ := rth_level_exists_l Z hw ob e Y n lev.unfold_l.1
  have leg := tree.leg_l Z pre dest src ((pre _ _).mpr ⟨rj,rt,rj'⟩)
  have map := sys.elementary_l Z leg src.2.2.1 dest.2.2.1
  have le := test.imp And.left And.left
  have grade := project _ _ _ _ _ _ _ leg src.2.2.1 src.2.2.2 le lev dst
  chaseₛ [map.inject] at p as ⟨p',_,pp⟩
  chaseₛ [map.inject] at h as ⟨h',_,hh⟩
  exact ⟨j,E,τ,p',h',rj',dst,pp,hh,grade.standard_l Z hw (tree.data_l Z ra src).2.1 ly
    src.2.2.1 dest.2.2.1 src.2.2.2 dest.2.2.2 wy lev dst map hp solid pp hh test⟩

end YesMetaZFC.SetTheory.LargeCardinal
