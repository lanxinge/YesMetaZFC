import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureProjectionTree

/-! # 实数量化构造新的集中完备测度表示 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 同一个实际投影树与全部见证前缀的推前池构成新的弱齐性表示。 -/
theorem rq_proj_measured_l (CM : M.Models ZFC) {ω P Q J C R V f F H T S U D G U' κ x : M.Domain}
    (h : Rq_proj_letters_d Z ω P Q J C R V f)
    (hw : M.IsOmega ω) (words : Fseq_space_d I ω Q F) (words' : Fseq_space_d I ω V H)
    (pull : Tr_pull_d I f F S T)
    (pool : Rq_complete_pool_d ω P κ U) (tags : Rq_proj_pool_d ω ω P R U D G U')
    (truth : ∀ r, Fn0_d ω ω r → (Tp_projection_d I ω ω Q F T r ↔ Td_measured_projection_d ω P Q T U r))
    (fx : Fn0_d ω ω x) :
    Tp_projection_d I ω ω V H S x ↔ Td_measured_projection_d ω R V S U' x := by
  refine ⟨?_,fun hit => hit.branch_l Z CM hw h.new words' fx⟩
  intro hit
  obtain ⟨y,r,fy,rp,pr⟩ := (h.projection_l Z hw words words' pull fx).mp hit
  have fr := fn0_of_function_l K (pr.elim fun _ h => h.2.2.1)
  obtain ⟨N,fn,sections,coh,thread⟩ := (truth r fr).mp pr
  have concentrated n μ (nμ : Rd_entry_d n μ N) :
      ∃ B X a, Rq_words_d n P X ∧ M.mem B μ ∧ Fn0_d n ω a ∧ M.MemberSubset a r ∧
        Td_tag_section_d n Q X T a B := by
    obtain ⟨B,ν,X,a,nν,bν,wX,fa,ar,hB⟩ := sections n (fn.bound_l nμ).1
    have eq := (fn0_function_l K fn).1.2 n ν μ nν nμ
    exact ⟨B,X,a,wX,eq ▸ bν,fa,ar,hB⟩
  have arity n μ (nμ : Rd_entry_d n μ N) :
      ∃ X, Rq_words_d n P X ∧ FilterZF.Maximal_d (ℳ := M) X μ := by
    obtain ⟨B,X,a,wX,bμ,_,_,sec⟩ := concentrated n μ nμ
    obtain ⟨m,Y,_,wY,maximal,_⟩ := pool μ (fn.bound_l nμ).2
    obtain ⟨b,bB⟩ := maximal.2.1 B bμ
    have e := (fn0_function_l K ((wY b).mp (maximal.1.1 B bμ b bB))).2.1.eq Z.1
      (fn0_function_l K ((wX b).mp ((sec b).mp bB).1)).2.1
    subst m
    have eq := Z.1.eq_of_same_members Y X fun b => (wY b).trans (wX b).symm
    exact ⟨X,wX,eq ▸ maximal⟩
  obtain ⟨L,fl,read,c₀,t₀⟩ := tags.tower_l Z CM h.support hw fy fn arity coh thread
  refine ⟨L,fl,?_,c₀,t₀⟩
  intro n nw
  obtain ⟨E,_,nE⟩ := fl.2.1 n nw
  obtain ⟨s,μ,X,Y,g,fs,sy,nμ,wX,wY,tag,push⟩ := read n E nE
  obtain ⟨B,X',a,wX',bμ,fa,ar,sec⟩ := concentrated n μ nμ
  have eq := Z.1.eq_of_same_members X' X fun b => (wX' b).trans (wX b).symm
  subst X'
  obtain ⟨X₀,w₀,ultra⟩ := arity n μ nμ
  have eX := Z.1.eq_of_same_members X₀ X fun b => (w₀ b).trans (wX b).symm
  subst X₀
  obtain ⟨b,fb,bx,_⟩ := ds_prefix_l I Z hw (fn0_function_l K fx) nw
  have sb := (ds_restrict_iff_l I fb (fn0_function_l K fx).1).mp bx
  have digits : Npair_d I ω J := ⟨C,h.codes,h.digits⟩
  obtain ⟨a',fa',pair⟩ := rp_exists_l I Z digits fb (fn0_function_l K fs)
  have sa := (rp_subset_l I digits fb (fn0_function_l K fs) pair rp).mpr ⟨sb,sy⟩
  have eq := ((ds_restrict_iff_l I fa' (fn0_function_l K fr).1).mpr sa).eq Z.1
    ((ds_restrict_iff_l I (fn0_function_l K fa) (fn0_function_l K fr).1).mpr ar)
  subst a'
  let ρ : Env M 4 := ⟨fun i => [b,S,n,V].get i,fun _ => b⟩
  let φ : UnarySchema 4 := {code := closedₛ (Formula.existsMem (.bound 2)
    (.conj (fn0_m (.bound 4) (.bound 5) .newest) (td_zip_m (.bound 2) (.bound 1) .newest)))}
  obtain ⟨D',sep⟩ := ZF.separation_exists_d Z φ ρ Y
  have section' : Td_tag_section_d n V Y S b D' := by
    intro v
    apply (sep v).trans
    simp only [schema_read, φ,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,fn0_sat_l Z.1,td_zip_sat_l Z.1]
    rfl
  obtain ⟨B',preimage⟩ := ed_pull_l Z X g D'
  have sub : M.MemberSubset B B' := by
    intro c cB
    obtain ⟨cX,u,uT,fu,old⟩ := (sec c).mp cB
    have fc := (wX c).mp cX
    obtain ⟨v,vY,cv⟩ := tag.2.2.1 c cX
    obtain ⟨_,fv,zv⟩ := (tag.1 c v).mp cv
    obtain ⟨w,fw,uw⟩ := ZF.fseq_compose_l I Z h.bij.1.1 (fn0_function_l K fu)
    obtain ⟨_,w',wS,uw'⟩ := (pull u).mp uT
    have zip := h.zip_l Z fu (fn0_of_function_l K fb) fs fc pair old zv uw
    exact (preimage c).mpr ⟨cX,v,(section' v).mpr ⟨vY,w,uw'.unique_l I Z.1 uw ▸ wS,fn0_of_function_l K fw,zip⟩,cv⟩
  have bμ' := ultra.1.2.2.1 B B' bμ sub (fun a ha => ((preimage a).mp ha).1)
  have dE := (push.member_l Z.1 (fun _ h => ((section' _).mp h).1) preimage).mpr bμ'
  exact ⟨D',E,Y,b,nE,dE,wY,fn0_of_function_l K fb,sb,section'⟩

/-- 实数量词的地面新表示保持原池的完备预算。所用重排树也可按同一图送入外模型。 -/
theorem rq_real_projection_l (CM : M.Models ZFC) {ω P Q J F T U κ : M.Domain}
    (hw : M.IsOmega ω) (pair : M.IsCartesianProduct I Q ω P) (digits : Npair_d I ω J)
    (words : Fseq_space_d I ω Q F) (tree : Tree_d F T) (small : M.CardinalLessOrEqual I U ω)
    (pool : Rq_complete_pool_d ω P κ U)
    (truth : ∀ r, Fn0_d ω ω r → (Tp_projection_d I ω ω Q F T r ↔ Td_measured_projection_d ω P Q T U r)) :
    ∃ C R V f H S U', Rq_proj_letters_d Z ω P Q J C R V f ∧ Fseq_space_d I ω V H ∧
      Tr_pull_d I f F S T ∧ Tree_d H S ∧ M.CardinalLessOrEqual I U' ω ∧ Rq_complete_pool_d ω R κ U' ∧
      ∀ x, Fn0_d ω ω x → (Tp_projection_d I ω ω V H S x ↔ Td_measured_projection_d ω R V S U' x) := by
  obtain ⟨C,R,V,f,h⟩ := rq_proj_letters_l Z pair digits
  obtain ⟨H,ws⟩ := ZF.fseq_space_exists_l I Z hw V
  obtain ⟨S,tr,pull⟩ := td_fiber_tree_image_l Z words ws tree h.bij
  obtain ⟨g,id⟩ := ZF.exists_identityBijection Z I ω
  obtain ⟨D,G,U',tags,sc⟩ := rq_proj_pool_l Z CM (A := ω) (P := P) (Q := R) (U := U) hw ⟨g,id.1⟩ small
  exact ⟨C,R,V,f,H,S,U',h,ws,pull,tr,sc,tags.complete_l Z pool,fun x fx =>
    rq_proj_measured_l Z CM h hw words ws pull pool tags truth fx⟩

end YesMetaZFC.SetTheory.LargeCardinal
