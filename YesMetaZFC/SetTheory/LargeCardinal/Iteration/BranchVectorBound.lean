import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BadBranchVector
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchOrdinalCofinality

/-! # 一个根序数的像同时界住复制树中的全部坏枝函数 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate It_vec_bound_d / it_vec_bound_m (o G H i a) in M using Z.1 :=
  ⟪∃ g t u D f, it_map_sat_l(G,o,i,g) ∧ rd_entry0_sat_l(a,t,g) ∧
    rd_entry0_sat_l(i,u,H) ∧ kpair0_sat_l(u,D,f) ∧
    (∀ b x, rd_entry0_sat_l(b,x,f) → x ∈ t)⟫

/-- 先在每个实际结点用其函数图的秩给一个值域界，再沿根边的序数共尾性
    回到原正规高度。只有 ω 个根序数需要取共同上界。 -/
theorem It_desc_vectors_d.bound_l (CM : M.Models ZFC)
    {ω T Q G B θ H C o z W R η : M.Domain}
    (vectors : It_desc_vectors_d Z ω T Q G B θ H C)
    (diagram : It_diagram_d I ω ω T Q G) (hw : M.IsOmega ω)
    (zero : ∀ x, ¬ M.mem x o) (oz : Rd_entry_d o z Q) (mW : Smem_d I z W R)
    (reg : M.IsRegularCardinal I η) (wη : M.mem ω η) (rank : V_d I η W)
    (cofinal : ∀ i j g, It_map_d G i j g → It_ord_cofinal_d Q i j g)
    (models : ∀ i c, Rd_entry_d i c Q → ∃ X S, Smem_d I c X S ∧ M.TransitiveSet X ∧
      ∀ x, M.mem x X → ∃ a, M.mem a X ∧ It_rank_at_d X x a)
    (capture : ∀ i u c X S, Rd_entry_d i u H → Rd_entry_d i c Q → Smem_d I c X S →
      ∃ D f, KPair_d M u D f ∧ M.mem f X) :
    ∃ γ, M.mem γ η ∧ M.mem γ W ∧ M.IsOrdinal γ ∧
      ∀ i, M.mem i ω → ∃ g γ', It_map_d G o i g ∧ Rd_entry_d γ γ' g ∧ M.IsOrdinal γ' ∧
        ∀ u D f b x, Rd_entry_d i u H → KPair_d M u D f → Rd_entry_d b x f → M.mem x γ' := by
  let kp := ZF.modelsKP Z
  let ρ : Env M 3 := ⟨fun i => [H,G,o].get i,fun _ => o⟩
  let φ : BinarySchema 3 := { code := closedₛ it_vec_bound_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat i a : φ.denote ρ i a ↔ It_vec_bound_d o G H i a :=
    readₛ it_vec_bound_sat_l Z ((ρ.push i).push a) ..
  obtain ⟨F,ff,rows⟩ := ZFC.uniformize_formula_l I CM φ ρ (X := ω) (Y := η) (by
    intro i hi
    obtain ⟨c,ic⟩ := (diagram.model_domain i).mp hi
    obtain ⟨X,S,m,tr,ranks⟩ := models i c ic
    obtain ⟨u,_,iu⟩ := vectors.function.2.1 i hi
    obtain ⟨D,f,p,fX⟩ := capture i u c X S iu ic m
    obtain ⟨a,aX,r⟩ := ranks f fX
    obtain ⟨V,hV,vr,fV⟩ := r.1
    obtain ⟨g,hg⟩ := diagram.map_l Z (diagram.order.root_l Z zero i hi)
    obtain ⟨β,βW,oβ,t,bt,lt⟩ := cofinal o i g hg z c W R X S oz ic mW.1.1 m.1.1 a aX (vr.ordinal_l hV)
    have βη := ZF.v_ordinal_height_l Z rank oβ βW
    refine ⟨β,βη,(sat i β).mpr ⟨g,t,u,D,f,hg,bt,iu,p,?_⟩⟩
    have map := diagram.elementary o i g z W R c X S hg oz ic mW.1 m.1
    have ot := map.ordinal_l Z hw (v_transitive_l I rank) tr mW m bt oβ
    intro b x bx
    obtain ⟨D',f',p',_,_,vals⟩ := vectors.rows i u iu
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M p p'
    have xV := (rd_entry_transitive_l (vr.transitive_l tr hV) fV bx).2
    exact ot.transitive a lt x (vr.ordinal_height_l Z tr hV (vals b x bx).1 xV))
  obtain ⟨A,rA⟩ := ZF.exists_range_of_setFunction Z I ff.1 ff.2.1
  obtain ⟨β,βη,upper⟩ := (reg.range_bounded_of_domain_mem Z I wη ff rA).exists_bound
  obtain ⟨γ,γη,βγ⟩ := reg.isLimitOrdinal.2.2 β βη
  have ord := reg.isCardinal.1.mem γη
  have γW := ZF.v_ordinal_mem_l I Z rank γη
  refine ⟨γ,γη,γW,ord,fun i hi => ?_⟩
  obtain ⟨a,_,ia⟩ := ff.2.2 i hi
  obtain ⟨g,t,u,D,f,hg,ai,iu,p,read⟩ := (sat i a).mp (rows i a ia)
  have aγ := (upper a ((rA a).mpr ⟨i,ia⟩)).elim
    (fun eq => eq.symm ▸ βγ) (ord.transitive β βγ a)
  obtain ⟨c,ic⟩ := (diagram.model_domain i).mp hi
  obtain ⟨X,S,m,tr,_⟩ := models i c ic
  have map := diagram.elementary o i g z W R c X S hg oz ic mW.1 m.1
  obtain ⟨γ',_,gg⟩ := map.1.1.2.2 γ γW
  have oγ' := map.ordinal_l Z hw (v_transitive_l I rank) tr mW m gg ord
  have tg := (Smap_d.member_l I Z hw mW m map ai gg).mp aγ
  refine ⟨g,γ',hg,gg,oγ',fun v E h b x iv vEh bx => ?_⟩
  have e := (fn0_function_l kp vectors.function).1.2 i v u iv iu
  have same := (kpair_injective_l M (e ▸ vEh) p).2
  exact oγ'.transitive t tg x (read b x (same ▸ bx))

end YesMetaZFC.SetTheory.LargeCardinal
