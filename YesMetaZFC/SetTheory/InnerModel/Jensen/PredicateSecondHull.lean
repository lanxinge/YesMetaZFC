import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateReflectedTheory

/-! # 反射指定第二行理论的有界壳

在第一投射层的一个壳内同时封闭三种查询。取壳内名字的全部单值结果，
得到原层中的 Σ₁ 见证壳，保留整张准确理论和指定的第二行成功见证。
若没有短 club，这个高层壳与旧高度的交有界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}

/-- 仍在原层中陈述，尚未坍塌。 -/
structure Rth_reflect_d (l : M.Models KP) (ω c A X D σ a p t H : M.Domain) : Prop where
  sub : M.MemberSubset H X
  rud : Rd_closed_d H
  param : M.mem p H
  skolem : ∃ γ L, M.IsOrdinal γ ∧ Ra_order_value_d A γ X L ∧ Ra_sw_closed_d l ω A X L H
  records : ∀ b, M.mem b σ → M.mem b H → ∀ q, M.mem q H → ∃ T, M.mem T H ∧ Rth_at_d D b q T
  success : ∀ z, M.mem z t → ∃ b, M.mem b σ ∧ M.mem b H ∧ ∃ q, M.mem q H ∧
    ∃ T, M.mem T H ∧ Rth_at_d D b q T ∧ ∃ u, Rd_quad_d u p b q T ∧ Ra_mc_row_d l ω c X a u z

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Rth_positive_d.hull_l (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal ν) (lu : Ja_value_d A ν U) (hu : Ra_height_d ν U)
    (kn : M.mem κ ν) (num : Ra_local_size_d κ ν U)
    (cut : Ra_power_cut_d A ν U κ β Y) (lb : M.IsLimitOrdinal β) (ht : Ra_height_d σ Y)
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X) (hs : Spred_d I c X A R)
    (proj : Ra_pr1_d k ω c X σ) (yx : M.MemberSubset Y X)
    (power : ∀ r, M.mem r σ → ∀ W, M.mem W X → M.MemberSubset W r → M.mem W Y)
    (sx : M.mem s X) (gen : Ra_r1_gen_d k ω c X σ s)
    (ns : M.mem ν σ) (st : M.MemberSubset σ θ) (base : Rth_base_d k ω c X θ D)
    (an : M.mem a ν) (px : M.mem p X) (tab : Rth_positive_d k ω c X D σ a p t)
    (ou : M.mem O U) :
    (∃ C, Ra_approach_d k κ ν U C) ∨
      ∃ H N b, M.mem N U ∧ M.TransitiveSet N ∧ M.mem O N ∧ M.mem a N ∧ M.MemberSubset t N ∧
        M.MemberSubset N H ∧ M.mem b ν ∧ (∀ y, M.mem y ν → M.mem y H → M.mem y b) ∧
        Rth_reflect_d k ω c A X D σ a p t H := by
  have ly := cut.level
  have uy := ja_value_mono_l K cut.above lu ly
  have cy := (ja_value_closed_l K lb.1 ly).1
  have cx := ja_value_closed_l K oa lx
  have sy : M.MemberSubset σ Y := fun x h => ((ht x).mp h).1
  have wy : M.MemberSubset ω Y := fun x h => sy x (ja_pr1_omega_l Z hw oa lx proj x h)
  have au := ((hu a).mp an).1
  have ax := yx _ (uy _ au)
  obtain_dep ⟨δ,N,_,nu,⟨_,od,ln,_⟩,on',an'⟩ := ja_layer_pair_l Z lim lu hu ou au
  have tn : M.MemberSubset t N := by
    intro z zt
    obtain_dep ⟨b,_,q,_,T,_,_,u,_,row⟩ := (tab z).mp zt
    obtain_dep ⟨Q,mc⟩ := ra_mc_exists_l Z (c := c) (C := X) (ρ := a) (p := u) hw
    obtain_dep ⟨e,zero,_⟩ := hw.1.1
    have base' : Rth_table_d k ω c X θ e a u Q := .inl ⟨zero,mc⟩
    exact base'.bounded_l Z hw (ja_value_closed_l K od ln).1 (ja_nat_subset_l Z hw ln an')
      (ja_value_trans_l K ln a an') _ ((mc z).mpr row)
  obtain_dep ⟨F,cf,vals⟩ := proj.low_values_l Z hw oa lx hs cx lb ly ht yx power sx
  obtain_dep ⟨G,W,cg,record,cw,read,back⟩ :=
    tab.named_l Z hw oa lx hs cx proj lb ly ht yx power sx gen st base ax px
  obtain_dep ⟨E,ey,ce,tag₀,tag₁,tag₂⟩ := ra_three_predicates_l Z lb.1 ly cf cg cw
  obtain_dep ⟨e,S,dst⟩ := spred_exists_l I Z ⟨a,uy _ au⟩ ey
  obtain_dep ⟨w,wy',name⟩ := gen.names_l Z hw oa lx hs cx cy wy sy yx sx px
  rcases cut.witness_hull_l Z hw lim lu hu kn num dst ce nu wy' with club |
      ⟨V,b,bn,vy,nv,_,wv,ωv,cv,wit,bound⟩
  · exact .inl club
  have ty := ja_value_trans_l K ly
  have seek₀ : Rnm_search_d Y V F := Rnm_witnesses_d.search_l Z dst ty vy wit cy tag₀
  have seek₁ : Rnm_search_d Y V G := Rnm_witnesses_d.search_l Z dst ty vy wit cy tag₁
  have seek₂ : Rnm_search_d Y V W := Rnm_witnesses_d.search_l Z dst ty vy wit cy tag₂
  obtain_dep ⟨H,hull⟩ := rnm_hull_l Z X A s V
  have vx : M.MemberSubset V X := fun x h => yx x (vy x h)
  have vh := hull.seed_l cv vx
  have low y (yy : M.mem y Y) := hull.low_l cy cv vy yx vals seek₀ yy
  have all (d) (ds : M.mem d σ) : Rth_full_d X D d := by
    intro q qx
    obtain_dep ⟨Q,mc⟩ := ra_mc_exists_l Z (c := c) (C := X) (ρ := d) (p := q) hw
    have ws := KP.ordinal_mem_transitive_of_subset_l k (hw.isOrdinal k) lim.1
      (ra_limit_omega_l Z hw lim) proj.1.transitive ns
    have qX := proj.all_tables_l Z hw oa lx hs ws ds qx mc
    exact ⟨Q,qX,base.read_l.mpr ⟨st _ ds,qx,qX,mc⟩⟩
  obtain_dep ⟨γ,L,og,ord⟩ := ja_order_rep_l Z oa lx
  refine .inr ⟨H,N,b,nu,ja_value_trans_l K ln,on',an',tn,fun _ h => vh _ (nv _ h),bn,?_,
    hull.sub_l,hull.rud_l Z hw oa lx hs cx cv ωv vx sx,(hull p).mpr ⟨px,w,wv,name⟩,
    ⟨γ,L,og,ord,hull.skolem_l Z hw oa lx hs og ord cv ωv vx sx⟩,?_,?_⟩
  · intro y yn yh
    exact bound y yn ((low y (uy _ ((hu _).mp yn).1)).mp yh)
  · intro d ds dh q qh
    exact hull.records_l Z hw oa lx lb ly ht yx power base low proj.1 all record seek₁ vy ds dh qh
  · intro z zt
    exact hull.success_l Z cy vy vh dst ty wit seek₂ read back (nv _ (tn _ zt)) zt

end YesMetaZFC.SetTheory.InnerModel
