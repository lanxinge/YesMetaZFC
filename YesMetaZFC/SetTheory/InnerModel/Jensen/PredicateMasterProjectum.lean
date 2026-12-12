import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterTruth
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteFold
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalCompression

/-! # 从主码缺失到序数投影上界

在实际低层有界核验每条赋值的有限折叠。长度、查询编号及返回值逐项
并入序数码。若第一投影严格更高，则分离编码像，再用一次有界分离
从初段恢复主码。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
private set_predicate Ra_mp_row_d / ra_mp_row_m (B ρ X J ω e q z) in M using k,k.1 :=
  ⟪z ∈ ρ ∧ ∃ x ∈ ρ, ∃ t ∈ B, ∃ j ∈ ω, ∃ s ∈ B, ∃ n ∈ ω, ∃ l ∈ ω, ∃ H ∈ B,
    ∃ b ∈ ρ, ∃ c ∈ ρ, ∃ d ∈ ρ, ∃ u ∈ X, ∃ v ∈ X, ∃ w ∈ X,
    kpair0_sat_l(q,x,t) ∧ kpair0_sat_l(t,j,s) ∧ Ra_ff_d(ρ,X,J,e,n,l,s,H,b) ∧
    kpair0_sat_l(u,n,b) ∧ kpair0_sat_l(v,j,c) ∧ kpair0_sat_l(w,x,d) ∧
    rd_entry0_sat_l(u,c,J) ∧ rd_entry0_sat_l(v,d,J) ∧ rd_entry0_sat_l(w,z,J)⟫

private theorem ra_mp_row_delta_l {d} (B ρ X J ω e q z : Term d) : (ra_mp_row_m B ρ X J ω e q z).IsDelta0 := by
  apply Formula.IsDelta0.conj (.mem ..)
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (kpair0_delta_l ..) <| .conj (kpair0_delta_l ..) <| .conj (ra_ff_delta_l ..) <|
    .conj (kpair0_delta_l ..) <| .conj (kpair0_delta_l ..) <| .conj (kpair0_delta_l ..) <|
    .conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))

private theorem Ra_mp_row_d.inject_l (Z : M.Models ZF) {B ρ X J ω e q q' z : M.Domain}
    (hw : M.IsOmega ω) (inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) J X ρ)
    (h : Ra_mp_row_d B ρ X J ω e q z) (h' : Ra_mp_row_d B ρ X J ω e q' z) : q = q' := by
  obtain_dep ⟨_,x,_,t,_,j,_,s,_,n,nw,l,_,H,_,b,_,c,_,d,_,u,_,v,_,w,_,kq,kt,fold,ku,kv,kw,uc,vd,wz⟩ := h
  obtain_dep ⟨_,x',_,t',_,j',_,s',_,n',_,l',_,H',_,b',_,c',_,d',_,u',_,v',_,w',_,kq',kt',fold',ku',kv',kw',uc',vd',wz'⟩ := h'
  have eq := inj.2 w w' z wz wz'
  subst w'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M kw kw'
  have eq := inj.2 v v' _ vd vd'
  subst v'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M kv kv'
  have eq := inj.2 u u' _ uc uc'
  subst u'
  obtain ⟨en,rfl⟩ := kpair_injective_l M ku ku'
  subst n'
  have eq := fold.1.eq Z.1 fold'.1
  subst l'
  have eq := fold.injective_l Z hw nw inj fold'
  subst s'
  have eq := kpair_unique_l M Z.1 kt kt'
  subst t'
  balance [kpair_unique_l, Z.1]

private theorem ra_mp_legal_l (Z : M.Models ZF) {ω A β B ρ X J e q x t j s n : M.Domain}
    (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (hB : Ja_value_d A β B) (height : Ra_height_d ρ B)
    (lim : M.IsLimitOrdinal ρ) (zero : Num_d 0 e)
    (hX : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) X ρ ρ)
    (f : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) J X ρ)
    (kq : KPair_d M q x t) (kt : KPair_d M t j s) (xr : M.mem x ρ) (jw : M.mem j ω) (nw : M.mem n ω)
    (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n ρ) : M.mem q B ∧ ∃ z, Ra_mp_row_d B ρ X J ω e q z := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  let cl := (ja_value_closed_l K ob hB).1
  have ωρ := ra_limit_omega_l Z hw lim
  have low y (yr : M.mem y ρ) := ((height y).mp yr).1
  have jB := low j (ωρ j jw)
  have sB := rd_finite_seq_mem_l Z hw cl (low x xr) nw (hs.mono_target_l I low)
  have tB := cl .opair j s j jB sB jB t (rd_opair_value_l Z.1 kt)
  have qB := cl .opair x t x (low x xr) tB (low x xr) q (rd_opair_value_l Z.1 kq)
  obtain_dep ⟨l,H,b,fold⟩ := ra_ff_exists_l Z hw zero (ωρ e (num_mem_l Z.1 hw zero)) hX f nw (fn0_of_function_l k hs)
  obtain_dep ⟨l',nl,lw⟩ := hw.1.2 n nw
  have eq := Structure.SuccessorOf.eq Z.1 nl fold.1
  subst l'
  have H' := fn0_function_l k fold.2.2.1
  have hB' := rd_finite_seq_mem_l Z hw cl (low x xr) lw (H'.mono_target_l I low)
  obtain_dep ⟨u,ku⟩ := I.total n b
  have uX := (hX u).mpr ⟨n,ωρ n nw,b,H'.output_mem_of_pairMember fold.2.2.2.2.1,ku⟩
  obtain_dep ⟨c,cr,uc⟩ := f.2.2 u uX
  obtain_dep ⟨v,kv⟩ := I.total j c
  have vX := (hX v).mpr ⟨j,ωρ j jw,c,cr,kv⟩
  obtain_dep ⟨d,dr,vd⟩ := f.2.2 v vX
  obtain_dep ⟨w,kw⟩ := I.total x d
  have wX := (hX w).mpr ⟨x,xr,d,dr,kw⟩
  obtain_dep ⟨z,zr,wz⟩ := f.2.2 w wX
  exact ⟨qB,z,zr,x,xr,t,tB,j,jw,s,sB,n,nw,l,lw,H,hB',b,H'.output_mem_of_pairMember fold.2.2.2.2.1,
    c,cr,d,dr,u,uX,v,vX,w,wX,kq,kt,fold,ku,kv,kw,uc,vd,wz⟩

/-- 缺失主码的序数界是该层第一投影的上界。 -/
theorem Ra_mc_d.projectum_le_l (Z : M.Models ZF) {ω A α e Y R ρ u Q σ : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hY : Ja_value_d A α Y)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) e Y A R) (lim : M.IsLimitOrdinal ρ)
    (uY : M.mem u Y) (code : Ra_mc_d (ZF.modelsKP Z) ω e Y ρ u Q) (missing : ¬ M.mem Q Y)
    (hσ : Ra_pr1_d (ZF.modelsKP Z) ω e Y σ) : M.MemberSubset σ ρ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K hY
  rcases KP.ordinal_trichotomy_l k hσ.1 lim.1 with eq | lt | lt
  · exact eq ▸ fun _ h => h
  · exact lim.1.transitive σ lt
  exfalso
  have rY : M.mem ρ Y := by
    obtain_dep ⟨τ,hτ,sub⟩ := ra_pr1_exists_l Z hw hs tr
    exact sub ρ (hσ.unique_l k hτ ▸ lt)
  have ωρ := ra_limit_omega_l Z hw lim
  have ωY : M.mem ω Y := by
    rcases KP.ordinal_trichotomy_l k (hw.isOrdinal k) lim.1 with e | l | g
    · exact e.symm ▸ rY
    · balance [tr ρ]
    · exact (KP.mem_irrefl_d k ρ (ωρ ρ g)).elim
  obtain_dep ⟨β,B,βa,bY,hB,height⟩ := ja_en_prefix_layer_l Z hw oa hY lim rY
  obtain_dep ⟨X,J,xY,jY,hX,inj⟩ := ja_square_into_l Z hw oa hY lim rY
  obtain_dep ⟨φ,hφ,cφ,test⟩ := code.definable_l Z hw oa hY hs rY uY
  obtain_dep ⟨f,zero,fw⟩ := hw.1.1
  have fY := tr ω ωY f fw
  have ob := oa.mem βa
  have every q (hq : M.mem q Q) : M.mem q B ∧ ∃ z, Ra_mp_row_d B ρ X J ω f q z := by
    obtain_dep ⟨x,t,j,s,kq,kt,xr,⟨n,nw,fs⟩,a,i,d,m,F,r,iw,idx,num,ha,h⟩ := (code q).mp hq
    have jw := oc_pair_natural_l I Z hw (sc_num_natural_l I Z hw num) iw idx
    exact ra_mp_legal_l Z hw ob hB height lim zero hX inj.1 kq kt xr jw nw fs
  -- 将主码真值与有界的序数编号合为一个 Σ₁ 查询。
  let N := smdl_structure_l I (R := R) hs.1.2.1
  let η : Env N 7 := ⟨fun j => [⟨B,bY⟩,⟨ρ,rY⟩,⟨X,xY⟩,⟨J,jY⟩,⟨ω,ωY⟩,⟨f,fY⟩,⟨u,uY⟩].get j,fun _ => ⟨u,uY⟩⟩
  let p : Formula 1 9 := .conj (.mem .newest (.bound 2))
    (ra_mp_row_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest (.bound 1))
  let arg : Fin 3 → Term 9 := fun j => .bound (([0,3,8] : List (Fin 9)).get j)
  have dp : p.IsDelta0 := .conj (.mem ..) (ra_mp_row_delta_l ..)
  have cp : p.FreeClosed := ⟨⟨rfl,rfl⟩,ra_mp_row_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl⟩
  obtain ⟨ψ,hψ,cψ,read⟩ := pr_s1_guard_l (.pure dp) (pr_base_closed_l p cp) (hφ.bind_l arg)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed arg (fun _ => rfl) φ).mpr cφ)
  obtain_dep ⟨a,n,F,r,i,m,s,ha,iw,mw,fs,run⟩ := pr_s1_query_l Z hw hs tr (fun _ h => h) uY
    (.existsE hψ) cψ η (fun j => (η.bound j).property)
  have image (z : N.Domain) : Ssk_wit_d I ω e Y u a i s z.val ↔ ∃ q, M.mem q B ∧ M.mem q Q ∧ Ra_mp_row_d B ρ X J ω f q z.val := by
    have turn (q : N.Domain) : Formula.satisfies ((η.push z).push q) ψ ↔
        M.mem q.val B ∧ M.mem q.val Q ∧ Ra_mp_row_d B ρ X J ω f q.val z.val := by
      have pure : Formula.satisfies ((η.push z).push q) (pr_base_m p) ↔
          M.mem q.val B ∧ Ra_mp_row_d B ρ X J ω f q.val z.val := by
        rw [pr_base_sat_l I k hs tr _ _ dp]
        simp only [p,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,ra_mp_row_sat_l k,pr_eval_l]
        rfl
      have truth : Formula.satisfies ((η.push z).push q) (φ.bind arg) ↔ M.mem q.val Q := by
        refine (Formula.satisfies_bind_closed_l ⟨φ,cφ⟩ _ (.bound 8) arg).trans
          ((Formula.closed_env_l φ cφ ?_).trans (test q))
        exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))
      refine (read ((η.push z).push q)).trans ((and_congr pure truth).trans ?_)
      exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩
    refine (run z).trans ((Formula.satisfies_exists_iff ..).trans ⟨?_,?_⟩)
    · rintro ⟨q,h⟩
      exact ⟨q.val,(turn q).mp h⟩
    · rintro ⟨q,b,h⟩
      let x : N.Domain := ⟨q,tr B bY q b⟩
      exact ⟨x,(turn x).mpr ⟨b,h⟩⟩
  obtain_dep ⟨E,eY,hE⟩ := hσ.separation_l Z lt ha mw fs uY iw
  have marks z : M.mem z E ↔ M.mem z ρ ∧ ∃ q, M.mem q B ∧ M.mem q Q ∧ Ra_mp_row_d B ρ X J ω f q z :=
    (hE z).trans (and_congr_right fun zr => image ⟨z,tr ρ rY z zr⟩)
  let χ : Delta0UnarySchema 7 := {
    code := closedₛ (Formula.existsMem (.bound 1)
      (ra_mp_row_m (.bound 8) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest))
    delta0 := deltaₛ .existsMem _ (ra_mp_row_delta_l ..) }
  let ξ : Env M 7 := ⟨fun j => [E,ρ,X,J,ω,f,B].get j,fun _ => B⟩
  have cap q : χ.toUnarySchema.denote ξ q ↔ ∃ z, M.mem z E ∧ Ra_mp_row_d B ρ X J ω f q z := by
    simp only [χ,schema_read,Formula.satisfies_existsMem_iff,ra_mp_row_sat_l k]
    rfl
  obtain_dep ⟨D,dY,hD⟩ := ja_separation_l Z oa hY bY χ ξ
    (Fin.cases eY (Fin.cases rY (Fin.cases xY (Fin.cases jY (Fin.cases ωY
      (Fin.cases fY (Fin.cases bY (fun j => j.elim0))))))))
  have eq : D = Q := Z.1.eq_of_same_members D Q fun q => ((hD q).trans (and_congr_right fun _ => cap q)).trans
    ⟨fun ⟨_,z,ze,c⟩ => by
      obtain_dep ⟨q',_,h,c'⟩ := ((marks z).mp ze).2
      exact (c'.inject_l Z hw inj c) ▸ h,fun h => by
      obtain_dep ⟨qB,z,c⟩ := every q h
      exact ⟨qB,z,(marks z).mpr ⟨c.1,q,qB,h,c⟩,c⟩⟩
  exact missing (eq ▸ dY)

end YesMetaZFC.SetTheory.InnerModel
