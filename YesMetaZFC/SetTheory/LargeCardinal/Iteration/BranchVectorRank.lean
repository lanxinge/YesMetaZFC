import YesMetaZFC.SetTheory.LargeCardinal.Iteration.WeakAnswerTreeSyntax
import YesMetaZFC.SetTheory.Collapse.RelationRank
import YesMetaZFC.SetTheory.RelationChain
import YesMetaZFC.SetTheory.Card.Omega

/-! # 共尾枝函数的逐点下降秩 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

section
variable (hE : Extensional M)

set_predicate It_vector_d / it_vector_m (ω γ B u) in M using hE :=
  ⟪∃ i f D, kpair0_sat_l(u,i,f) ∧ i ∈ ω ∧ Fn0_d(D,γ,f) ∧
    (∀ b, b ∈ D ↔ b ∈ B ∧ i ∈ b)⟫

set_predicate It_vector_lt_d / it_vector_lt_m (T B u v) in M using hE :=
  ⟪∃ i f j g, kpair0_sat_l(u,i,f) ∧ kpair0_sat_l(v,j,g) ∧ j ∈ i ∧ rd_entry0_sat_l(j,i,T) ∧
    (∀ b ∈ B, i ∈ b → ∀ a c, rd_entry0_sat_l(b,a,f) → rd_entry0_sat_l(b,c,g) → a ∈ c)⟫

end

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- ω 上严格沿树序递增的实际序列生成同一棵树的共尾枝。 -/
theorem it_cofinal_trace_l {ω T f : M.Domain} (hw : M.IsOmega ω) (tree : It_order_d ω T)
    (ff : M.IsSetFunctionFromTo I f ω ω)
    (step : ∀ i j a b, M.SuccessorOf j i → Rd_entry_d i a f → Rd_entry_d j b f → M.mem a b ∧ Rd_entry_d a b T) :
    (∀ i, M.mem i ω → ∃ j a, Rd_entry_d j a f ∧ M.mem i a) ∧
      ∃ B, It_branch_d ω T B ∧ ∀ i a, Rd_entry_d i a f → M.mem a B := by
  let ρ : Env M 1 := ⟨fun _ => T,fun _ => T⟩
  let φ : BinarySchema 1 := { code := closedₛ .conj (.mem (.bound 1) .newest) (rd_entry0_m (.bound 1) .newest (.bound 2)) }
  have sat a b : φ.denote ρ a b ↔ M.mem a b ∧ Rd_entry_d a b T := by
    apply (BinarySchema.read_open _ _ ρ a b).trans
    exact (Formula.satisfies_conj_iff ..).trans (and_congr (Formula.satisfies_mem_iff ..) (rd_entry0_sat_l Z.1 ..))
  have chain i j a b (ij : M.mem i j) (ia : Rd_entry_d i a f) (jb : Rd_entry_d j b f) :=
    (sat a b).mp (ZF.rel_chain_l I Z φ ρ hw ff (fun x y z _ _ hz xy yz =>
      (sat x z).mpr ⟨(tree.ordinal.mem hz).transitive y ((sat y z).mp yz).1 x ((sat x y).mp xy).1,
      tree.trans x y z ((sat x y).mp xy).2 ((sat y z).mp yz).2⟩)
      (fun i j a b h ia jb => (sat a b).mpr (step i j a b h ia jb)) i j a b ij ia jb)
  have inject : M.IsSetInjective I f := by
    intro i j a ia ja
    rcases tree.ordinal.wellOrder.linear.compare i (ff.input_mem_of_pairMember ia) j (ff.input_mem_of_pairMember ja) with eq | lt | gt
    · exact Z.1.eq_of_same_members _ _ eq
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) a (chain i j a a lt ia ja).1).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) a (chain j i a a gt ja ia).1).elim
  have above i (hi : M.mem i ω) : ∃ j a, Rd_entry_d j a f ∧ M.mem i a := by
    apply Classical.byContradiction
    intro no
    obtain_dep ⟨l,hl,hlo⟩ := hw.1.2 i hi
    have small j a (ja : Rd_entry_d j a f) : M.mem a l := by
      rcases tree.ordinal.wellOrder.linear.compare a (ff.output_mem_of_pairMember ja) i hi with eq | lt | gt
      · exact (Z.1.eq_of_same_members a i eq).symm ▸ hl.predecessor_mem
      · exact (hl a).mpr (.inl lt)
      · exact (no ⟨j,a,ja,gt⟩).elim
    exact ZF.omega_not_le_finite_l I Z hw l hlo
      ⟨f,fn0_function_l (ZF.modelsKP Z) ((fn0_of_function_l (ZF.modelsKP Z) ff).retarget_l small),inject⟩
  let φ₁ : UnarySchema 2 := { code := closedₛ .existsE (.existsE (.conj
    (rd_entry0_m (.bound 1) .newest (.bound 4)) (rd_entry0_m (.bound 2) .newest (.bound 3)))) }
  let η : Env M 2 := ⟨Fin.cases T (fun _ => f),fun _ => T⟩
  have reads x : φ₁.denote η x ↔ ∃ i a, Rd_entry_d i a f ∧ Rd_entry_d x a T := by
    simp only [φ₁,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨B,bs⟩ := ZF.separation_exists_d Z φ₁ η ω
  have read x : M.mem x B ↔ ∃ i a, Rd_entry_d i a f ∧ Rd_entry_d x a T := by
    exact (bs x).trans ⟨fun h => (reads x).mp h.2,fun ⟨i,a,ia,xa⟩ => ⟨(tree.bound x a xa).1,(reads x).mpr ⟨i,a,ia,xa⟩⟩⟩
  have include₀ i a (ia : Rd_entry_d i a f) := (read a).mpr ⟨i,a,ia,tree.refl a (ff.output_mem_of_pairMember ia)⟩
  refine ⟨above,B,⟨fun x hx => ((bs x).mp hx).1,?_,?_,?_⟩,include₀⟩
  · intro x y hx hy
    obtain_dep ⟨i,a,ia,xa⟩ := (read x).mp hx
    obtain_dep ⟨j,b,jb,yb⟩ := (read y).mp hy
    rcases tree.ordinal.wellOrder.linear.compare i (ff.input_mem_of_pairMember ia) j (ff.input_mem_of_pairMember jb) with eq | lt | gt
    · have e := Z.1.eq_of_same_members _ _ eq
      exact tree.chain x y b (ff.1.2 j a b (e ▸ ia) jb ▸ xa) yb
    · exact tree.chain x y b (tree.trans x a b xa (chain i j a b lt ia jb).2) yb
    · exact tree.chain x y a xa (tree.trans y b a yb (chain j i b a gt jb ia).2)
  · intro x y xy hy
    obtain_dep ⟨j,b,jb,yb⟩ := (read y).mp hy
    exact (read x).mpr ⟨j,b,jb,tree.trans x y b xy yb⟩
  · intro i hi
    obtain_dep ⟨j,a,ja,lt⟩ := above i hi
    exact ⟨a,include₀ j a ja,.inr lt⟩

/-- Neeman 2.12 的实际良基关系。所有共尾枝组成一个集合，节点保存经过指定
    树节点的枝到同一序数的函数，边在后继节点的全部枝上逐点严格下降。 -/
theorem it_branch_vector_rank_l {ω T γ B : M.Domain} (hw : M.IsOmega ω) (tree : It_order_d ω T)
    (dc : Dc_d I ω) (branches : ∀ b, M.mem b B ↔ It_branch_d ω T b) :
    ∃ C R θ F, (∀ u, M.mem u C ↔ It_vector_d ω γ B u) ∧
      M.IsSetRelationOn I R C ∧
      (∀ u v, Rd_entry_d u v R ↔ M.mem u C ∧ M.mem v C ∧ It_vector_lt_d T B u v) ∧
      Wf_rel_d C R ∧ M.IsOrdinal θ ∧ M.IsSetFunctionFromTo I F C θ ∧
      M.IsSetSurjectiveOnto I F C θ ∧ Wr_d I C R F := by
  obtain_dep ⟨D,pair⟩ := ZF.exists_cartesianProduct Z I B γ
  obtain_dep ⟨K,pk⟩ := ZF.exists_powerSet Z D
  obtain_dep ⟨L,letters⟩ := ZF.exists_cartesianProduct Z I ω K
  let η : Env M 3 := ⟨Fin.cases B (Fin.cases γ (fun _ => ω)),fun _ => B⟩
  let χ : UnarySchema 3 := { code := closedₛ it_vector_m (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨C,cs⟩ := ZF.separation_exists_d Z χ η L
  have carrier u : M.mem u C ↔ It_vector_d ω γ B u := by
    have sat : χ.denote η u ↔ It_vector_d ω γ B u := readₛ it_vector_sat_l Z.1 (η.push u) ..
    refine (cs u).trans ⟨fun h => sat.mp h.2,fun h => ⟨?_,sat.mpr h⟩⟩
    obtain_dep ⟨i,f,D',p,hi,fn,vs⟩ := h
    refine (letters u).mpr ⟨i,hi,f,(pk f).mpr ?_,p⟩
    intro z hz
    obtain_dep ⟨a,ha,b,hb,p⟩ := fn.1 z hz
    exact (pair z).mpr ⟨a,((vs a).mp ha).1,b,hb,p⟩
  let σ : Env M 2 := ⟨Fin.cases B (fun _ => T),fun _ => B⟩
  let φ : BinarySchema 2 := { code := closedₛ it_vector_lt_m (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨R,rC,rs⟩ := ZF.exists_setRelationOn_of_denote Z I φ σ C
  have rel u v : Rd_entry_d u v R ↔ M.mem u C ∧ M.mem v C ∧ It_vector_lt_d T B u v :=
    (rs u v).trans (and_congr_right fun _ => and_congr_right fun _ => readₛ it_vector_lt_sat_l Z.1 ((σ.push u).push v) ..)
  have wf : Wf_rel_d C R := by
    apply wf_of_no_desc_l Z dc
    intro f ff desc
    let ρ : Env M 1 := ⟨fun _ => f,fun _ => f⟩
    let φ : BinarySchema 1 := { code := closedₛ .existsE (.existsE (.conj
      (rd_entry0_m (.bound 3) (.bound 1) (.bound 4)) (kpair0_m (.bound 1) (.bound 2) .newest))) }
    have sat i a : φ.denote ρ i a ↔ ∃ u g, Rd_entry_d i u f ∧ KPair_d M u a g := by
      simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1,kpair0_sat_l Z.1]; rfl
    have uniq i u v (iu : Rd_entry_d i u f) (iv : Rd_entry_d i v f) :=
      (fn0_function_l (ZF.modelsKP Z) ff).1.2 i u v iu iv
    obtain_dep ⟨g,gf,gs⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := ω) (target := ω)
      (fun i hi => by
        obtain_dep ⟨u,hu,iu⟩ := ff.2.1 i hi
        obtain_dep ⟨a,h,D,uh,ha,_,_⟩ := (carrier u).mp hu
        exact ⟨a,(sat i a).mpr ⟨u,h,iu,uh⟩⟩)
      (fun i _ a b ha hb => by
        obtain_dep ⟨u,h,iu,uh⟩ := (sat i a).mp ha
        obtain_dep ⟨v,k,iv,vk⟩ := (sat i b).mp hb
        exact (kpair_injective_l M (uniq i u v iu iv ▸ uh) vk).1)
      (fun i a _ ha => by
        obtain_dep ⟨u,h,iu,uh⟩ := (sat i a).mp ha
        obtain_dep ⟨b,k,D,uk,hb,_,_⟩ := (carrier u).mp (ff.bound_l iu).2
        exact (kpair_injective_l M uk uh).1 ▸ hb)
    have gr i a (ia : Rd_entry_d i a g) := (sat i a).mp ((gs i a).mp ia).2
    have edge i j a b (su : M.SuccessorOf j i) (ia : Rd_entry_d i a g) (jb : Rd_entry_d j b g) :
        M.mem a b ∧ Rd_entry_d a b T := by
      obtain_dep ⟨u,h,iu,uh⟩ := gr i a ia
      obtain_dep ⟨v,k,jv,vk⟩ := gr j b jb
      obtain_dep ⟨b',k',a',h',vk',uh',lt,ab,_⟩ := ((rel v u).mp (desc i j u v su iu jv)).2.2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M uh' uh
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M vk' vk
      exact ⟨lt,ab⟩
    obtain_dep ⟨_,b,br,on⟩ := it_cofinal_trace_l Z hw tree gf edge
    have bB := (branches b).mpr br
    -- 沿同一条真实枝取值，把原下降列变成序数中的实际下降列。
    let τ : Env M 2 := ⟨Fin.cases b (fun _ => f),fun _ => b⟩
    let θ : BinarySchema 2 := { code := closedₛ .existsE (.existsE (.existsE (.conj
      (rd_entry0_m (.bound 4) (.bound 2) (.bound 6)) (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
        (rd_entry0_m (.bound 5) (.bound 3) .newest))))) }
    have ev i x : θ.denote τ i x ↔ ∃ u a h, Rd_entry_d i u f ∧ KPair_d M u a h ∧ Rd_entry_d b x h := by
      simp only [θ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1,kpair0_sat_l Z.1]; rfl
    have row {i u a h} (iu : Rd_entry_d i u f) (uh : KPair_d M u a h) : ∃ D, Fn0_d D γ h ∧ M.mem b D := by
      obtain_dep ⟨j,k,D,uk,hj,fn,vs⟩ := (carrier u).mp (ff.bound_l iu).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M uk uh
      have ij := (gs i j).mpr ⟨(ff.bound_l iu).1,(sat i j).mpr ⟨u,k,iu,uh⟩⟩
      exact ⟨D,fn,(vs b).mpr ⟨bB,on i j ij⟩⟩
    obtain_dep ⟨v,vf,vs⟩ := ZF.exists_setFunctionFromTo_of_denote Z I θ τ (source := ω) (target := γ)
      (fun i hi => by
        obtain_dep ⟨u,hu,iu⟩ := ff.2.1 i hi
        obtain_dep ⟨a,h,D,uh,_,_,_⟩ := (carrier u).mp hu
        obtain_dep ⟨D,fn,bd⟩ := row iu uh
        obtain_dep ⟨x,_,hx⟩ := fn.2.1 b bd
        exact ⟨x,(ev i x).mpr ⟨u,a,h,iu,uh,hx⟩⟩)
      (fun i _ x y hx hy => by
        obtain_dep ⟨u,a,h,iu,uh,bx⟩ := (ev i x).mp hx
        obtain_dep ⟨w,a',h',iw,wh,by'⟩ := (ev i y).mp hy
        have eq := uniq i u w iu iw
        subst w
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M wh uh
        obtain_dep ⟨D,fn,_⟩ := row iu uh
        exact (fn0_function_l (ZF.modelsKP Z) fn).1.2 b x y bx by')
      (fun i x _ hx => by
        obtain_dep ⟨u,a,h,iu,uh,bx⟩ := (ev i x).mp hx
        obtain_dep ⟨D,fn,_⟩ := row iu uh
        exact (fn.bound_l bx).2)
    obtain_dep ⟨S,ws,ss⟩ := wf_membership_l Z γ
    exact wf_no_desc_l Z hw ws (fn0_of_function_l (ZF.modelsKP Z) vf) (by
      intro i j x y su ix jy
      obtain_dep ⟨u,a,h,iu,uh,bx⟩ := (ev i x).mp ((vs i x).mp ix).2
      obtain_dep ⟨w,a',h',jw,wh,by'⟩ := (ev j y).mp ((vs j y).mp jy).2
      obtain_dep ⟨a₁,k,a₀,l,wk,ul,_,_,lt⟩ := ((rel w u).mp (desc i j u w su iu jw)).2.2
      have ja := (gs j a').mpr ⟨(ff.bound_l jw).1,(sat j a').mpr ⟨w,h',jw,wh⟩⟩
      obtain_dep ⟨ea,eh⟩ := kpair_injective_l M wk wh
      have eq := (kpair_injective_l M ul uh).2
      have yx := lt b bB (ea.symm ▸ on j a' ja) y x (eh.symm ▸ by') (eq.symm ▸ bx)
      exact (ss y x).mpr ⟨vf.output_mem_of_pairMember jy,vf.output_mem_of_pairMember ix,yx⟩)
  obtain_dep ⟨θ,F,hθ,hF,onto,rank⟩ := wr_exists_l I Z wf
  exact_pack ⟨C,R,θ,F,carrier,rC,rel,wf,hθ,hF,onto,rank⟩

end YesMetaZFC.SetTheory.LargeCardinal
