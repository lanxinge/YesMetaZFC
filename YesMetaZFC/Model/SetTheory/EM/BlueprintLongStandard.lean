import YesMetaZFC.Model.SetTheory.EM.BlueprintLong
import YesMetaZFC.Model.SetTheory.EM.BlueprintAtoms

/-! # 标准嵌套项进入实际全长度秩图 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)

noncomputable def bl_tag_d (o p x : M.Domain) : M.Domain ⊕ M.Domain → Prop :=
  Sum.elim (KPair_d M x o) (KPair_d M x p)

noncomputable def bl_args_l {B α : M.Domain} (b : List {x // M.mem x α})
    (r : List {x // M.mem x B}) : Fin (b.length + r.length + 1) → M.Domain ⊕ M.Domain :=
  Fin.lastCases (.inl B) (fun i => Sum.map Subtype.val Subtype.val (wt_parameter_gen_l b r i))

noncomputable def bl_term_m {ω T : M.Domain} {n : Nat} (t : Wt_term_m (Fin n) (St_label_m I ω T)) :
    Formula 0 (n+1+1) :=
  st_term_m I t (fun i => .bound i.castSucc.castSucc) (.bound (Fin.last n).castSucc) (.bound (Fin.last (n+1)))

noncomputable def Bl_code_d {ω B α T : M.Domain} (o p l w : M.Domain) (s : Bp_term_m I ω B α T) : Prop :=
  ∃ (b : List {x // M.mem x α}) (r : List {x // M.mem x B})
      (t : Wt_term_m (Fin (b.length + r.length)) (St_label_m I ω T))
      (v : Fin (b.length + r.length + 1) → M.Domain),
    (∀ a, a ∈ b ↔ a ∈ s.ord_support) ∧ wt_parameters_expand_l b r t = s ∧
    (∀ i, bl_tag_d o p (v i) (bl_args_l b r i)) ∧ Wt_seq_d I v w ∧
    ∃ a i, KPair_d M l a i ∧ St_code_d I ω (bl_term_m z t) a i

/-- 把标准嵌套项编译成一个实际平坦项。支撑排序仍使用原序数支撑算法。 -/
theorem bl_code_l {ω B α T c X C S D K o p B₀ A W F : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (weak : Wsk_d I ω c X B C S T D K)
    (abc : Ep_alphabet_d α B₀ A o p) (bb : M.mem B B₀) (sub : M.MemberSubset B B₀)
    (words : Fseq_space_d I ω A W) (dom : M.IsCartesianProduct I F T W)
    (s : Bp_term_m I ω B α T) :
    ∃ a l w, M.mem a F ∧ KPair_d M a l w ∧ Bl_code_d z o p l w s := by
  let J := kp_pair_l (ZF.modelsKP z)
  obtain_dep ⟨b,r,_,cover,_,t,_,es,_⟩ := wt_common_parameters_l z.1 oa s s
  have bs a : a ∈ b ↔ a ∈ s.ord_support := (cover a).trans or_self_iff
  obtain_dep ⟨l,ar,lf⟩ := st_label_exists_l I z hw weak (bl_term_m z t)
    (st_term_closed_l I t _ _ _ (fun _ => rfl) rfl rfl)
  rcases l with ⟨n,φ,hφ,L,hL⟩
  change n = b.length + r.length + 1 at ar
  subst n
  change HEq φ (bl_term_m z t) at lf
  cases lf
  obtain_dep ⟨a₀,i₀,li,lc⟩ := hL
  obtain ⟨v,hv⟩ := wt_collect_l (fun i : Fin (b.length + r.length + 1) => show
      ∃ x, M.mem x A ∧ bl_tag_d o p x (bl_args_l b r i) from by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · obtain_dep ⟨x,ox⟩ := J.total o B
      exact ⟨x,(abc.read x).mpr (Or.inl ⟨B,bb,ox⟩),
        by simpa [bl_args_l,bl_tag_d] using (show KPair_d M x o B from ox)⟩
    · rw [bl_args_l,Fin.lastCases_castSucc]
      refine Fin.addCases (motive := fun j => ∃ x, M.mem x A ∧
        bl_tag_d o p x (Sum.map Subtype.val Subtype.val (wt_parameter_gen_l b r j))) ?_ ?_ j
      · intro j
        obtain_dep ⟨x,px⟩ := J.total p (b.get j).val
        exact ⟨x,(abc.read x).mpr (Or.inr ⟨_,(b.get j).property,px⟩),
          by simpa [wt_parameter_gen_l,bl_tag_d] using (show KPair_d M x p (b.get j).val from px)⟩
      · intro j
        obtain_dep ⟨x,ox⟩ := J.total o (r.get j).val
        exact ⟨x,(abc.read x).mpr (Or.inl ⟨_,sub _ (r.get j).property,ox⟩),
          by simpa [wt_parameter_gen_l,bl_tag_d] using (show KPair_d M x o (r.get j).val from ox)⟩)
  obtain_dep ⟨w,ws⟩ := wt_seq_exists_l I (ZF.modelsKP z) v
  obtain_dep ⟨n,hn⟩ := num_exists_l (ZF.modelsKP z) (b.length + r.length + 1)
  have wW := (words w).mpr ⟨n,num_mem_l z.1 hw hn,ws.function_l I (ZF.modelsKP z) hn (fun i => (hv i).1)⟩
  obtain_dep ⟨a,la⟩ := J.total L.val w
  exact_pack ⟨a,L.val,w,(dom a).mpr ⟨L.val,L.property,w,wW,la⟩,la,
    b,r,t,v,bs,es,(fun i => (hv i).2),ws,a₀,i₀,li,lc⟩

/-- 真实赋值覆盖原项的支撑，当且仅当覆盖编译得到的平坦参数词。 -/
theorem Bl_code_d.covers_l {ω B α T o p l w f : M.Domain} (ne : o ≠ p)
    {s : Bp_term_m I ω B α T} (code : Bl_code_d z o p l w s) :
    Bl_covers_d p w f ↔ ∀ a, a ∈ s.ord_support → ∃ x, Rd_entry_d a.val x f := by
  obtain_dep ⟨b,r,t,v,bs,_,tags,word,_,_,_,_⟩ := code
  have read a : Bl_uses_d p w a ↔ ∃ j : Fin b.length, (b.get j).val = a := by
    constructor
    · rintro ⟨i,q,iq,qa⟩
      obtain ⟨j,_,rfl⟩ := (word.entries i q).mp iq
      revert qa
      refine Fin.lastCases ?_ (fun j => ?_) j
      · intro qa
        have tb : KPair_d M (v (Fin.last _)) o B := by simpa [bl_args_l,bl_tag_d] using tags (Fin.last _)
        exact (ne (kpair_injective_l M tb qa).1).elim
      · refine Fin.addCases ?_ ?_ j
        · intro k qa
          have tb : KPair_d M (v (Fin.castAdd r.length k).castSucc) p (b.get k).val := by
            simpa [bl_args_l,wt_parameter_gen_l,bl_tag_d] using tags (Fin.castAdd r.length k).castSucc
          exact ⟨k,(kpair_injective_l M tb qa).2⟩
        · intro k qa
          have tb : KPair_d M (v (Fin.natAdd b.length k).castSucc) o (r.get k).val := by
            simpa only [bl_args_l,Fin.lastCases_castSucc,wt_parameter_gen_l,Fin.addCases_right,
              Sum.map_inl,bl_tag_d,Sum.elim_inl] using tags (Fin.natAdd b.length k).castSucc
          exact (ne (kpair_injective_l M tb qa).1).elim
    · rintro ⟨j,rfl⟩
      let k : Fin (b.length + r.length + 1) := (Fin.castAdd r.length j).castSucc
      obtain_dep ⟨i,ni⟩ := num_exists_l (ZF.modelsKP z) k.val
      exact ⟨i,v k,(word.entries i _).mpr ⟨k,ni,rfl⟩,
        by simpa [k,bl_args_l,wt_parameter_gen_l,bl_tag_d] using tags k⟩
  constructor
  · intro h a ha
    obtain_dep ⟨j,ej⟩ := List.get_of_mem ((bs a).mpr ha)
    exact h _ ((read _).mpr ⟨j,congrArg Subtype.val ej⟩)
  · intro h a ha
    obtain_dep ⟨j,ej⟩ := (read a).mp ha
    exact ej ▸ h _ ((bs _).mp (List.get_mem b j))

set_option maxHeartbeats 400000 in
/-- 任意覆盖支撑的真实赋值下，编译出的平坦项读取原标准项值。 -/
theorem Bl_code_d.value_l {ω B α T o p l w f c X R U V D K H Q : M.Domain}
    (hw : M.IsOmega ω) (ne : o ≠ p) (source : Smem_d I c X R) (tr : M.TransitiveSet X)
    (weak : Wsk_d I ω c X B U V T D K) (subB : M.MemberSubset B X) (subH : M.MemberSubset H X)
    (ff : M.IsSetFunctionFromTo I f Q H) {s : Bp_term_m I ω B α T}
    (code : Bl_code_d z o p l w s)
    (v : {x // M.mem x B} ⊕ {x // M.mem x α} → M.Domain)
    (bc : ∀ a, v (.inl a) = a.val) (oc : ∀ a, a ∈ s.ord_support → Rd_entry_d a.val (v (.inr a)) f)
    {x : M.Domain} (ev : Ep_eval_d I ω c X B o p l w f x) :
    Wt_eval_d I K v (St_realize_m I s) x := by
  obtain_dep ⟨b,r,t,d,bs,expand,tags,word,a,i,li,lc⟩ := code
  obtain_dep ⟨w',q,rel,inst,lq,vx⟩ := ev
  have vx := (wsk_choice_decode_l I li lq).mp vx
  have hx : M.mem x X := vx.elim (fun h => h.1) (fun h => h.2 ▸ weak.point)
  let N := smdl_structure_l I (R := R) source.1.2.1
  let u : N.Domain := ⟨B,weak.point⟩
  let e : Fin (b.length + r.length) → M.Domain := v ∘ wt_parameter_gen_l b r
  have ex j : M.mem (e j) X := by
    refine Fin.addCases (motive := fun j => M.mem (e j) X) ?_ ?_ j
    · intro k
      simpa [e,wt_parameter_gen_l] using subH _ (ff.output_mem_of_pairMember (oc _ ((bs _).mp (List.get_mem b k))))
    · intro k
      simpa [e,wt_parameter_gen_l,bc] using subB _ (r.get k).property
  let v₀ : Fin (b.length + r.length + 1) → N.Domain := Fin.lastCases u (fun j => ⟨e j,ex j⟩)
  have vLast : v₀ (Fin.last _) = u := Fin.lastCases_last (motive := fun _ => N.Domain) ..
  have vCast j : v₀ j.castSucc = ⟨e j,ex j⟩ := Fin.lastCases_castSucc (motive := fun _ => N.Domain) ..
  have letter j y : Ep_read_d o p f (d j) y ↔ (v₀ j).val = y := by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · have tg := tags (Fin.last _)
      simp only [bl_args_l,Fin.lastCases_last,bl_tag_d,Sum.elim_inl] at tg
      rw [vLast]
      constructor
      · rintro (h | ⟨_,h,_⟩)
        · simpa [v₀,u] using (kpair_injective_l M tg h).2
        · exact (ne (kpair_injective_l M tg h).1).elim
      · intro eq
        exact Or.inl ((show B = y by simpa [v₀,u] using eq) ▸ tg)
    · rw [vCast]
      refine Fin.addCases ?_ ?_ j
      · intro k
        have tp : KPair_d M (d (Fin.castAdd r.length k).castSucc) p (b.get k).val := by
          simpa [bl_args_l,wt_parameter_gen_l,bl_tag_d] using tags (Fin.castAdd r.length k).castSucc
        have kv := oc (b.get k) ((bs _).mp (List.get_mem b k))
        have ke : e (Fin.castAdd r.length k) = v (.inr (b.get k)) := by simp [e,wt_parameter_gen_l]
        constructor
        · rintro (h | ⟨j,h,jy⟩)
          · exact (ne (kpair_injective_l M h tp).1).elim
          · obtain_dep ⟨_,eq⟩ := kpair_injective_l M tp h
            exact ke.trans (ff.1.2 _ _ _ kv (eq.symm ▸ jy))
        · intro eq
          exact Or.inr ⟨_,tp,(ke.symm.trans eq) ▸ kv⟩
      · intro k
        have to : KPair_d M (d (Fin.natAdd b.length k).castSucc) o (r.get k).val := by
          simpa only [bl_args_l,Fin.lastCases_castSucc,wt_parameter_gen_l,Fin.addCases_right,
            Sum.map_inl,bl_tag_d,Sum.elim_inl] using tags (Fin.natAdd b.length k).castSucc
        have into : e (Fin.natAdd b.length k) = (r.get k).val := by simp [e,wt_parameter_gen_l,bc]
        constructor
        · rintro (h | ⟨_,h,_⟩)
          · exact into.trans (kpair_injective_l M to h).2
          · exact (ne (kpair_injective_l M to h).1).elim
        · intro eq
          exact Or.inl ((into.symm.trans eq) ▸ to)
  have seq : Wt_seq_d I (fun j => (v₀ j).val) w' := by
    refine ⟨rel,fun n y => (inst n y).trans ⟨?_,?_⟩⟩
    · rintro ⟨a,na,ay⟩
      obtain_dep ⟨j,nj,eq⟩ := (word.entries n a).mp na
      exact ⟨j,nj,(letter j y).mp (eq.symm ▸ ay)⟩
    · rintro ⟨j,nj,jy⟩
      exact ⟨d j,(word.entries n _).mpr ⟨j,nj,rfl⟩,(letter j y).mpr jy⟩
  let y : N.Domain := ⟨x,hx⟩
  have got := (lc.value_l I z hw source.1 u y v₀ (fun _ => u) seq).mp vx
  rw [st_pad_self_l] at got
  let ext := smem_ext_l I source.1 source.2 tr z.1
  have sat (y : N.Domain) : St_pred_d (bl_term_m z t) (fun _ => u) v₀ y ↔
      Wt_eval_d I K e (St_realize_m I t) y.val := by
    let σ := St_env_m (fun _ => u) v₀ y
    have hB : (Term.bound (Fin.last _).castSucc : Term (b.length + r.length + 1 + 1)).eval σ = u := by
      change Fin.lastCases y v₀ (Fin.last _).castSucc = u
      rw [Fin.lastCases_castSucc]
      exact vLast
    have read := st_term_sat_l I z hw source.1 u weak ext t σ
      (fun j => .bound j.castSucc.castSucc) (.bound (Fin.last _).castSucc) (.bound (Fin.last _)) hB
    have es : (fun j : Fin (b.length + r.length) =>
        ((Term.bound j.castSucc.castSucc : Term (b.length + r.length + 1 + 1)).eval σ).val) = e := by
      funext j
      change (Fin.lastCases (motive := fun _ => N.Domain) y v₀ j.castSucc.castSucc).val = e j
      rw [Fin.lastCases_castSucc,vCast]
    have ey : (Term.bound (Fin.last _) : Term (b.length + r.length + 1 + 1)).eval σ = y :=
      Fin.lastCases_last (motive := fun _ => N.Domain) ..
    exact read.trans (by rw [es,ey])
  have val : Wt_eval_d I K e (St_realize_m I t) y.val := by
    rcases got with got | ⟨bad,_⟩
    · exact (sat y).mp got.1
    · obtain_dep ⟨x,hx,ev⟩ := wt_eval_total_l I (ZF.modelsKP z) hw weak e ex (St_realize_m I t)
      exact (bad ⟨⟨x,hx⟩,(sat ⟨x,hx⟩).mpr ev,fun a ha => Subtype.ext
        (wt_eval_unique_l I z.1 weak.graph.1 e _ ((sat a).mp ha) ev)⟩).elim
  exact expand ▸ (st_eval_rename_l I z.1 weak.graph.1 (wt_parameter_gen_l b r) v t x).mpr val

end YesMetaZFC.SetTheory.Internal
