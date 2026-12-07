import YesMetaZFC.SetTheory.Pmax.Iteration.RelationArchiveReindex

/-! # 完整数字档案坍塌后的实际坏历史 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

/-- 从任一通过检验的档案恢复实际坏历史，且传递坍塌包含整个固定参数集。
    每个固定槽位由原编号读出同一个实际值。 -/
theorem il_bad_archive_collapse_l (kp : M.Models KP) (sep : Sep_schema_d M)
    {ω P I J E S A k θ h : M.Domain} (rank : Wc_iso_d I J θ h) (ref : Wc_iso_d E S A k)
    {fixed : List (Fin 22 × {j : M.Domain // M.mem j E})}
    (archive : Il_bad_archive_d (kp_pair_l kp) ω P I J E S fixed) :
    ∃ (B p : M.Domain) (w : Fin 22 → M.Domain),
      M.TransitiveSet B ∧ M.MemberSubset A B ∧ M.mem p B ∧ (∀ i, M.mem (w i) B) ∧
      Rt_tuple_d w p ∧ Il_bad_cols_d kp w ∧
      ∀ q ∈ fixed, ∀ a, Rd_entry_d q.2.val a k → w q.1 = a := by
  obtain_dep ⟨D,R,e,_,_,typed,test,ext,⟨F,hF⟩,H,hH,atFixed⟩ := archive
  obtain_dep ⟨B,K,p,w,iso,out,read,tuple,hist,eq⟩ :=
    il_bad_root_numbered_read_l kp sep (typed (Fin.last 22)) (fun i => typed i.castSucc) test ext rank hF ref hH
  refine_pack ⟨B,p,w,iso.transitive,?_,(iso.function.bound_l out).2,
    fun i => (iso.function.bound_l (read i)).2,tuple,hist,?_⟩
  · intro a aA
    obtain_dep ⟨j,jE,ja⟩ := ref.onto a aA
    obtain_dep ⟨x,xD,jx⟩ := hH.1.2.1 j jE
    obtain_dep ⟨b,bB,xb⟩ := iso.function.2.1 x xD
    exact hH.read_l kp sep ref iso j x a b jx ja xb ▸ bB
  · exact fun q hq a ja => eq q.1 q.2.val a (atFixed q hq) ja

/-- 地面公式读出的原参数值在坍塌后的坏历史中逐槽相等。 -/
theorem il_param_archive_collapse_l (kp : M.Models KP) (sep : Sep_schema_d M)
    {ω P θ A : M.Domain} {want : List (Fin 22 × M.Domain)}
    (archive : Il_param_archive_d (kp_pair_l kp) ω P θ A want) :
    ∃ (B p : M.Domain) (w : Fin 22 → M.Domain),
      M.TransitiveSet B ∧ M.MemberSubset A B ∧ M.mem p B ∧ (∀ i, M.mem (w i) B) ∧
      Rt_tuple_d w p ∧ Il_bad_cols_d kp w ∧ ∀ q ∈ want, w q.1 = q.2 := by
  obtain_dep ⟨I,J,h,E,S,k,_,_,rank,ref,D,R,e,dw,rp,typed,bad,ext,rk,H,match',read⟩ := archive
  obtain ⟨code,values⟩ : ∃ code : {q // q ∈ want} → {i : M.Domain // M.mem i E},
      ∀ q, Rd_entry_d (code q).val q.val.2 k ∧ Rd_entry_d (code q).val (e q.val.1.castSucc.castSucc).val H := by
    refine Classical.axiomOfChoice (r := fun (q : {q // q ∈ want})
      (i : {i : M.Domain // M.mem i E}) =>
        Rd_entry_d i.val q.val.2 k ∧ Rd_entry_d i.val (e q.val.1.castSucc.castSucc).val H) ?_
    intro q
    obtain_dep ⟨i,hi,ia,iv⟩ := read q.val q.property
    exact ⟨⟨i,hi⟩,ia,iv⟩
  let fixed := want.attach.map (fun q => (q.val.1,code q))
  have numbered : Il_bad_archive_d (kp_pair_l kp) ω P I J E S fixed := by
    refine_pack ⟨D,R,e,dw,rp,typed,bad,ext,rk,H,match',?_⟩
    intro q hq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hq
    exact (values x).2
  obtain_dep ⟨B,p,w,tr,sub,hp,inside,tuple,hist,agree⟩ := il_bad_archive_collapse_l kp sep rank ref numbered
  refine_pack ⟨B,p,w,tr,sub,hp,inside,tuple,hist,?_⟩
  intro q hq
  let x : {p // p ∈ want} := ⟨q,hq⟩
  exact agree (q.1,code x) (List.mem_map.mpr ⟨x,List.mem_attach _ x,rfl⟩) q.2 (values x).1

/-- 由带秩的实际坏窗口码直接生成地面公式所需档案。
    通过原参数匹配交换图，将实码的实际槽位值对回见证编号。 -/
theorem il_param_archive_of_real_l (kp : M.Models KP) {ω b D R o P θ I J h A E S k H B K F : M.Domain}
    {v w : Fin 22 → M.Domain} (test : Il_bad_real_d (kp_pair_l kp) ω b D R o v)
    (square : ∀ p, M.mem p P ↔ ∃ x, M.mem x ω ∧ ∃ y, M.mem y ω ∧ KPair_d M p x y)
    (iw : M.MemberSubset I ω) (ew : M.MemberSubset E ω)
    (rank : Wc_iso_d I J θ h) (ref : Wc_iso_d E S A k) (ranked : Il_rank_num_d D R I J F)
    (ext : Wc_ext_d D R) (matched : Il_anchor0_d E S D R H) (iso : Wc_iso_d D R B K)
    (cp : Cp0_d E D B H K k) (read : ∀ i, Rd_entry_d (v i) (w i) K)
    (want : List (Fin 22 × M.Domain)) (fixed : ∀ q ∈ want, M.mem q.2 A ∧ w q.1 = q.2) :
    Il_param_archive_d (kp_pair_l kp) ω P θ A want := by
  obtain_dep ⟨_,⟨U,rel,_,diag,rr,digits⟩,od,_,typed,bad⟩ := test
  have dw x (hx : M.mem x D) : M.mem x ω := (rel.2 x x ((diag x).mp hx)).1
  have rw : M.MemberSubset R P := by
    intro p hp
    obtain_dep ⟨x,y,c⟩ := rr p hp
    obtain_dep ⟨hx,hy,_,_⟩ := (digits x y).mp ⟨p,c,hp⟩
    exact (square p).mpr ⟨x,dw x hx,y,dw y hy,c⟩
  let o' : {x : M.Domain // M.mem x ω} := ⟨o,dw o od⟩
  let e : Rt_env ω 23 := Fin.lastCases o' (Fin.lastCases o' (fun i => ⟨v i,dw _ (typed i)⟩))
  have eroot : (e (Fin.last 22).castSucc).val = o := by simp only [e,Fin.lastCases_castSucc,Fin.lastCases_last,o']
  have eslots i : (e (Fin.castSucc (Fin.castSucc i))).val = v i := by simp only [e,Fin.lastCases_castSucc]
  have inside (i : Fin 23) : M.mem (e i.castSucc).val D := by
    refine Fin.lastCases (motive := fun i => M.mem (e i.castSucc).val D) ?_ (fun i => ?_) i
    · exact eroot.symm ▸ od
    · exact (eslots i).symm ▸ typed i
  refine_pack ⟨I,J,h,E,S,k,iw,ew,rank,ref,D,R,e,dw,rw,inside,?_,ext,⟨F,ranked⟩,H,matched,?_⟩
  · simpa only [eroot,eslots] using bad
  · intro q hq
    obtain ⟨ha,eq⟩ := fixed q hq
    obtain_dep ⟨i,hi,ia⟩ := ref.onto q.2 ha
    obtain_dep ⟨x,hx,ix⟩ := matched.1.2.1 i hi
    have xa := (cp.value_l matched.1 iso.function ix).mp ia
    have va : Rd_entry_d (v q.1) q.2 K := eq ▸ read q.1
    have same := iso.injective x hx (v q.1) (typed q.1) q.2 (iso.function.bound_l va).2 xa va
    refine ⟨i,hi,ia,?_⟩
    simpa only [eslots] using (same ▸ ix : Rd_entry_d i (v q.1) H)

end YesMetaZFC.SetTheory.Pmax
