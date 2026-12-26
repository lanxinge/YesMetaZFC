import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyFamily
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.ShiftRoot

/-! # 共同分支的逐行复制判据 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j γ P i x a b A V t h D F : M.Domain}
variable {p α β m E B J L Q T U W G N ρ σ θ O z : M.Domain}
variable {τ v y l δ : M.Domain}
variable {A' F' G' J' N' O' P' Q' R' T' U' V' X' b' c' p' δ' : M.Domain}

/-- 起点的单站检验可以直接用给定的站间图和两侧的实际行记录进行。 -/
def Ilc_single_d (l : M.Models KP) (ω m V P V' P' L i : M.Domain) : Prop :=
  ∃ j X A c R θ Y B e S β D ρ E σ, Ilc_link_d L i i j ∧
    Ili_view_d l V P i X A c R θ ∧ Ili_view_d l V' P' i Y B e S β ∧
    Rth_level_d l ω c X θ m D ρ ∧ Rth_level_d l ω e Y β m E σ ∧
    Ra_delta_map_d l X Y j ∧
    (Ilc_good_d l ω V P V' P' L m i ↔ Rth_lift_d j D ρ E σ)

/-- 指定站号和内部行号后的两树检验。即使起点的复制失败，仍保留失败的行。 -/
def Ilc_pair_d (l : M.Models KP) (ω α δ δ' U V F R P U' V' F' R' P' L τ i m : M.Domain) : Prop :=
  Ilc_single_d l ω m V P V' P' L i ∧
    (Ilc_stop_d l ω U V F R P i α m ∨ Ilc_stop_d l ω U' V' F' R' P' i α m ∨
    ∃ J N N' p p' Y A e S β W E b' Q γ,
      ∃ a : Ili_view_d l V P α Y A e S β, ∃ b : Ili_view_d l V' P' α W E b' Q γ,
      Ilc_run_d l ω δ U J N V F R P i α m p Y A e S β a ∧
      Ilc_run_d l ω δ' U' J N' V' F' R' P' i α m p' W E b' Q γ b ∧
      Ilc_comparison_d l ω m α J V F P V' F' P' L i p τ a b)

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
theoremₛ Ilc_parallel_d.single_l (hw : M.IsOmega ω) (sync : Ilc_parallel_d k ω α T O G R T' O' G' R' L)
    (one : Ili_tree_d k ω δ U V F P) (two : Ili_tree_d k ω δ' U' V' F' P')
    (small : Ilc_small_d k V P V' P' α L)
    (ia : M.mem i α) (id : M.mem i δ) (id' : M.mem i δ') (mw : M.mem m ω) :
    Ilc_single_d k ω m V P V' P' L i := by
  haveₛ⟨t,j,link⟩ := sync.raw.total _ ia
  obtain rfl := sync.index link
  haveₛ⟨X,A,c,Q,θ,a⟩ := one.view_l Z id
  haveₛ⟨Y,B,e,S,β,b⟩ := two.view_l Z id'
  have ot := (one.data_l Z id a).2.2.2
  have ob := (two.data_l Z id' b).2.2.2
  haveₛ⟨D,ρ,lo⟩ := rth_level_exists_l Z hw ot c X m mw
  haveₛ⟨E,σ,hi⟩ := rth_level_exists_l Z hw ob e Y m mw
  refine ⟨j,X,A,c,Q,θ,Y,B,e,S,β,D,ρ,E,σ,link,a,b,lo,hi,small ia link a b,
    ⟨fun ok => ok _ _ link _ _ _ _ _ a _ _ _ _ _ b _ _ _ _ lo hi,?_⟩⟩
  intro lift v h mark _ _ _ _ _ x _ _ _ _ _ y _ _ _ _ src dst
  obtain rfl := sync.index mark
  obtain rfl := sync.unique link mark
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := a.unique_l k x
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := b.unique_l k y
  obtain ⟨rfl,rfl⟩ := lo.unique_l Z hw ot src
  obtain ⟨rfl,rfl⟩ := hi.unique_l Z hw ob dst
  exact lift
end

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (src : It_tree_d Z ω c α T O G R)
    (dst : It_tree_d Z ω c' α T' O' G' R')
    (sync : Ilc_parallel_d k ω α T O G R T' O' G' R' L)
    (left : It_limit_extension_d Z ω c α T O G R B δ U V F)
    (right : It_limit_extension_d Z ω c' α T' O' G' R' B δ' U' V' F')
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
    (targets : ∀ i e, Rd_entry_d i e O' → It_mem_d I e)
include CM src sync left right models targets

/-- 在共同分支的任意起点，直接用同一份复制表检验。 -/
theoremₛ Ilc_parallel_d.pair_l
    (root : Smem_d I c X Q) (base : Ra_level_d A X) (zero : ∀ x, ¬ M.mem x z)
    (root' : Smem_d I c' X' Q') (base' : Ra_level_d A' X')
    (labels : Itp_predicate_d δ z V F A P) (labels' : Itp_predicate_d δ' z V' F' A' P')
    (take : ∀ N, M.MemberSubset N α → Ilc_raw_d k N V F N V' F' L ∧
        ∀ P P', Ilc_small_d k V P V' P' N L)
    (whole : Ilc_whole_d k ω α B O O' V F V' F' L τ)
    (lim : M.IsLimitOrdinal α) (ib : M.mem i B) (ia : M.mem i α) (mw : M.mem m ω) :
    Ilc_pair_d k ω α δ δ' U V F R P U' V' F' R' P' L τ i m := by
  have old := left.models_l Z models
  have new := right.models_l Z targets
  have one := labels.indexed_l CM left.tree old root base zero
  have two := labels'.indexed_l CM right.tree new root' base' zero
  have it := (left.order _ _).mpr (.inr ⟨rfl,.inr ib⟩)
  have it' := (right.order _ _).mpr (.inr ⟨rfl,.inr ib⟩)
  have small := (take α (fun _ h => h)).2 P P'
  refine ⟨sync.single_l Z src.omega one two small ia (one.graph.order.bound _ _ it).1
    (two.graph.order.bound _ _ it').1 mw,?_⟩
  rcases labels.prepare_l CM left.tree old root base zero it ia lim mw with stop | ⟨J,_,_,_,_,_,_,_,_,run⟩
  · exact .inl stop
  right
  rcases labels'.prepare_l CM right.tree new root' base' zero it' ia lim mw with stop | ⟨J',_,_,_,_,_,_,_,_,run'⟩
  · exact .inl stop
  obtain rfl := sync.interval_l Z left right run.tail.interval run'.tail.interval
  exact .inr ⟨J,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,run,run',
    sync.compare_l CM src left right models targets take whole run run'⟩

end YesMetaZFC.SetTheory.LargeCardinal
