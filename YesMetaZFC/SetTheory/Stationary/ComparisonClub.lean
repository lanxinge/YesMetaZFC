import YesMetaZFC.SetTheory.Stationary.ComparisonSeed
open scoped YesMetaZFC.Tactic.Slim

/-! # 在低塔上方固定参数的比较好壳函数 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable {ω δ V β D U L i θ C J Y F Q T W A B B' : M.Domain}

/-- 将错误见证分离在幂集中。若没有避开它们的有限元函数，这个集合本身
就是塔条件。接受它的泛型将把错误读到恰好坍塌回原壳的种子上。 -/
theoremₛ mq_good_club_l (u : Nat → M.Domain) (onto : Function.Surjective u)
    (woodin : Woodin_d I δ) (rank : V_d I δ V) (low : M.mem δ β)
    (ms : Ms_scheme_d Z ω β D U L i θ C J Y F)
    (nodes : ∀ p, M.mem p W ↔ M.mem p F ∧ Rq_complement_node_d ω D Q T U i θ J θ p)
    (quad : Rd_quad_d A θ W B B') (left : Fn0_d ω ω B) (right : Fn0_d ω ω B')
    {P₀ Q₀ X c R₀ a K} (src : Mq_source_d Z ω P₀ Q₀ A X c R₀ a K) (xV : M.mem X V) :
    ∃ S f, Fseq_space_d I ω X S ∧ M.IsSetFunctionFromTo I f S X ∧
      ∀ Y, Fs_closed_d I ω f Y → ¬ Mq_bad_d Z ω X P₀ Q₀ a A Y := by
  classical
  have hw := src.clock
  obtain ⟨_,_,_,_,reg,_,_,_⟩ := id woodin
  obtain ⟨S,space⟩ := ZF.fseq_space_exists_l I Z hw X
  obtainₛ Y₀, pow := ⟪𝒫(X)⟫
  obtainₛ H, bad := ⟪y ∈ Y₀ | Mq_bad_d(ω,X,P₀,Q₀,a,A,y)⟫
  have hV := v_subset_mem_l I rank (v_power_mem_l I rank reg.isLimitOrdinal xV pow)
    (fun x h => ((bad x).mp h).1)
  apply Classical.byContradiction
  intro no
  have all f (fn : M.IsSetFunctionFromTo I f S X) :
      ∃ y, M.mem y H ∧ Fs_closed_d I ω f y := by
    apply Classical.byContradiction
    intro none
    exact no ⟨S,f,space,fn,fun y closed hy =>
      none ⟨y,(bad _).mpr ⟨(pow _).mpr (hy.1.subset_l I),hy⟩,closed⟩⟩
  obtain ⟨f₀,ff,_⟩ := ZF.exists_constantFunction Z I (source := S) (src.small _ src.numbers)
  obtain ⟨y,yh,_⟩ := all f₀ ff
  have stat : Cs_stationary_d I ω X S H :=
    ⟨⟨space,fun y hy => (pow y).mp ((bad y).mp hy).1,⟨y,yh⟩,all⟩,
      fun y hy => ((bad y).mp hy).2.2.1⟩
  have un := stat.1.union_l I Z hw
  obtain ⟨P,carrier⟩ := ct_carrier_exists_l I Z ω V
  obtain ⟨R,order,O,_⟩ := ct_order_exists_l Z carrier
  have hp := (carrier H).mpr ⟨⟨hV,X,S,un,stat.1⟩,stat.2⟩
  obtain ⟨G,g,accepted⟩ := internal_generic_l O u onto hp
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ hp))
  obtain ⟨e,checks,ef,ei⟩ := check_map_l O Z g accepted
  have ground x := (gval_check_map_l O Z g accepted e checks x (e x)).mpr rfl
  obtain ⟨π,pi,pf,copies,w,iw,_,ew,num,_⟩ := ct_reals_l CM hw woodin rank carrier order g e ei ef ground
  obtain ⟨j,image⟩ := Classical.axiomOfChoice (ft_image_total_l Z order g)
  have points (p : M.Domain) (gp : G p) : ∃ z, M.mem z p := by
    balance via [((carrier p).mp (g.proper _ gp).1).1]
  obtain rfl := (ft_image_eq_l Z order g points iw (image ω)).mpr rfl
  have fixA := mq_parameter_fixed_l CM hw woodin rank carrier order g e ei ef ground π pi pf copies
    image ew (fun n hn => num n _ hn (image n)) ms low nodes quad left right
  exact mq_seed_false_l CM hw woodin rank carrier order g e ei ef ground π pi pf copies image ew
    src xV un accepted fixA (fun y yh => ((bad y).mp yh).2)

end YesMetaZFC.SetTheory.Stationary
