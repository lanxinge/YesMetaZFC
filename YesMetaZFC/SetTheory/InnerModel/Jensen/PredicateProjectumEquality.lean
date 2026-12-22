import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProjectumLayer
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaProjectum

/-! # 第一投射与第零行纯理论投射的相等性

在第一投射严格超过 ω 时，对应宏层是较早宏层的并。
在任一严格较低界上取完整表，把全体可能条目装进较早层。
投射以下的编号使它成为原层的集合。反向在投射处只需取一个缺失截面。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {Y : M.Domain}
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X A R) (proj : Ra_pr1_d k ω c X σ) (ws : M.mem ω σ)
include hw oa lx hs proj ws

/-- 只用内部第一投射，外部可以已经将它坍缩。 -/
theoremₛ Ra_pr1_d.all_tables_l (ds : M.mem d σ) (px : M.mem p X)
    (tab : Ra_mc_d k ω c X d p Q) : M.mem Q X := by
  obtain_dep ⟨τ,other,sub⟩ := ra_pr1_exists_l Z hw hs (ja_value_trans_l K lx)
  obtain rfl := proj.unique_l k other
  obtain_dep ⟨β,V,ob,ba,vx,_,lv,ht⟩ := ja_pr1_layer_l Z hw oa lx sub proj
  have lb := proj.limit_index_l Z hw oa lx hs ws ob lv ht ba
  have dv := ((ht d).mp ds).1
  obtain_dep ⟨δ,db,Y,ly,dy⟩ := (ja_limit_l K lb lv d).mp dv
  obtain_dep ⟨T,r,f,tv,tr,yt,rs,fv,inj⟩ := ja_earlier_number_l Z hw lb lv ht (ja_value_mem_l K db ly lv)
  obtain_dep ⟨e,zero,_⟩ := hw.1.1
  have base : Rth_table_d k ω c X σ e d p Q := .inl ⟨zero,tab⟩
  have low := base.bounded_l Z hw (ja_value_closed_l K (ob.mem db) ly).1
    (ja_nat_subset_l Z hw ly dy) (ja_value_trans_l K ly d dy)
  exact proj.table_mem_l Z hw oa lx hs (ja_value_closed_l K oa lx) rs
    (ja_value_trans_l K lx _ (sub _ rs)) (vx _ fv) inj (vx _ tv) (vx _ dv) px tab
    (fun z h => tr _ yt _ (low z h))

theoremₛ Ra_pr1_d.pure_l (ht : Ra_height_d θ X) (base : Rth_base_d k ω c X θ D) :
    Rth_project_d θ X D σ := by
  obtain_dep ⟨τ,other,sub⟩ := ra_pr1_exists_l Z hw hs (ja_value_trans_l K lx)
  obtain rfl := proj.unique_l k other
  have ot := (ht.nonempty_limit_l Z oa lx (sub ω ws)).1
  have st : M.MemberSubset σ θ := fun x h => (ht x).mpr ⟨sub _ h,proj.1.mem h⟩
  constructor
  · rcases KP.ordinal_trichotomy_l k proj.1 ot with eq | lt | gt
    · exact .inl eq
    · refine .inr ⟨lt,fun full => ?_⟩
      obtain_dep ⟨W,miss,defW⟩ := proj.2.1
      have sx := ((ht σ).mp lt).1
      exact miss (base.separate_l Z hw oa lx hs (ja_value_closed_l K oa lx) proj.1 sx full sx
        (fun _ h => h) defW)
    · exact (KP.mem_irrefl_d k θ (st _ gt)).elim
  · intro d ds p px
    obtain_dep ⟨Q,tab⟩ := ra_mc_exists_l Z (c := c) (C := X) (ρ := d) (p := p) hw
    have qx := proj.all_tables_l Z hw oa lx hs ws ds px tab
    exact ⟨Q,qx,base.read_l.mpr ⟨st _ ds,px,qx,tab⟩⟩

theoremₛ Rth_level_d.first_eq_l (ht : Ra_height_d θ X)
    (lev : Rth_level_d k ω c X θ n D ρ) (zero : Num_d 0 n) : ρ = σ := by
  obtain_dep ⟨x,xx⟩ := hs.1.2.1
  exact lev.unfold_l.2.1.unique_l k (ht.nonempty_limit_l Z oa lx xx).1
    (proj.pure_l Z hw oa lx hs ws ht (lev.zero_l zero))

end YesMetaZFC.SetTheory.InnerModel
