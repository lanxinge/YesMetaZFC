import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateJoinImage
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateSequence
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateNormalizeStep

section _merged_0_TemplateNormalizeZero
/-! # 零元参数列的实际前缀重编 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate Kq_zero_word_d / kq_zero_word_m (ω o n r t) in M :=
  ⟪Fn0_d(n,ω,r) ∧ Fn0_d(n,ω,t) ∧ ∀ k ∈ n, rd_entry0_sat_l(k,o,t)⟫

theorem kq_zero_word_delta_l {d} (ω o n r t : Term d) : (kq_zero_word_m ω o n r t).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) (.forallMem _ (rd_entry0_delta_l ..)))

theorem kq_zero_graph_l {ω o F : M.Domain} (ow : M.mem o ω) (space : Fseq_space_d I ω ω F) :
    ∃ g, Pf_map_d I ω F g ∧ ∀ r t n, Rd_entry_d r t g → M.mem n ω → Fn0_d n ω r →
      Kq_zero_word_d ω o n r t := by
  let ρ : Env M 2 := ⟨fun i => [ω,o].get i,fun _ => o⟩
  let φ : BinarySchema 2 := {code := closedₛ (Formula.existsMem (.bound 2)
    (kq_zero_word_m (.bound 3) (.bound 4) .newest (.bound 2) (.bound 1)))}
  have sat r t : φ.denote ρ r t ↔ ∃ n, M.mem n ω ∧ Kq_zero_word_d ω o n r t := by
    apply (BinarySchema.read_open _ _ ρ r t).trans
    exact (Formula.satisfies_existsMem_iff ..).trans (exists_congr fun n => and_congr_right fun _ =>
      kq_zero_word_sat_l Z.1 (((ρ.push r).push t).push n) ..)
  obtain_dep ⟨g,fn,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := F) (target := F)
    (fun r rF => by
      obtain_dep ⟨n,nw,fr⟩ := (space r).mp rF
      obtain_dep ⟨t,ft,h⟩ := ZF.exists_constantFunction Z I (source := n) ow
      exact ⟨t,(sat r t).mpr ⟨n,nw,fn0_of_function_l K fr,fn0_of_function_l K ft,
        fun k kn => (h k o).mpr ⟨kn,rfl⟩⟩⟩)
    (fun r _ t t' h h' => by
      obtain_dep ⟨n,_,fr,ft,read⟩ := (sat r t).mp h
      obtain_dep ⟨m,_,fr',ft',read'⟩ := (sat r t').mp h'
      have eq := (fn0_function_l K fr').2.1.eq Z.1 (fn0_function_l K fr).2.1
      subst m
      exact (fn0_function_l K ft).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K ft').1.1
        (fun k a => ⟨fun ka => (fn0_function_l K ft).1.2 k o a (read k (ft.bound_l ka).1) ka ▸ read' k (ft.bound_l ka).1,
          fun ka => (fn0_function_l K ft').1.2 k o a (read' k (ft'.bound_l ka).1) ka ▸ read k (ft'.bound_l ka).1⟩))
    (fun r t _ h => by
      obtain_dep ⟨n,nw,_,ft,_⟩ := (sat r t).mp h
      exact (space t).mpr ⟨n,nw,fn0_function_l K ft⟩)
  have read r t n (rt : Rd_entry_d r t g) (_ : M.mem n ω) (fr : Fn0_d n ω r) :
      Kq_zero_word_d ω o n r t := by
    obtain_dep ⟨m,_,cert⟩ := (sat r t).mp ((graph r t).mp rt).2
    have eq := (fn0_function_l K cert.1).2.1.eq Z.1 (fn0_function_l K fr).2.1
    exact eq ▸ cert
  refine ⟨g,⟨fn,fun r t n rt nw fr => (read r t n rt nw fr).2.1,?_⟩,read⟩
  intro r t r' t' rt rt' inc
  obtain_dep ⟨n,nw,fr⟩ := (space r).mp (fn.input_mem_of_pairMember rt)
  obtain_dep ⟨m,mw,fr'⟩ := (space r').mp (fn.input_mem_of_pairMember rt')
  obtain_dep ⟨_,ft,h⟩ := read r t n rt nw (fn0_of_function_l K fr)
  obtain_dep ⟨_,_,h'⟩ := read r' t' m rt' mw (fn0_of_function_l K fr')
  intro p pt
  obtain_dep ⟨k,kn,a,_,code⟩ := ft.1 p pt
  have ka : Rd_entry_d k a t := ⟨p,code,pt⟩
  have km : M.mem k m := by
    obtain_dep ⟨b,_,kb⟩ := fr.2.2 k kn
    obtain_dep ⟨q,tag,qr⟩ := kb
    exact fr'.input_mem_of_pairMember ⟨q,tag,inc q qr⟩
  have eq := (fn0_function_l K ft).1.2 k a o ka (h k kn)
  subst a
  obtain_dep ⟨q,tag,qt⟩ := h' k km
  exact kpair_unique_l M Z.1 tag code ▸ qt

theorem kq_zero_graph_image_l {E : Structure.{v}} (ZE : E.Models ZF)
    (e : M.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, E.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {ω o F g : M.Domain} (map : Pf_map_d I ω F g)
    (read : ∀ r t n, Rd_entry_d r t g → M.mem n ω → Fn0_d n ω r → Kq_zero_word_d ω o n r t) :
    Pf_map_d (kp_pair_l (ZF.modelsKP ZE)) (e ω) (e F) (e g) ∧
      ∀ r t n, Rd_entry_d r t (e g) → E.mem n (e ω) → Fn0_d n (e ω) r → Kq_zero_word_d (e ω) (e o) n r t := by
  refine ⟨pf_map_image_l Z ZE e ei ef map,fun r t n rt nw fr => ?_⟩
  obtain_dep ⟨r₀,t₀,rt₀,rfl,rfl⟩ := (image_entries_l e ef map.function.1.1 r t).mp rt
  obtain ⟨n₀,nw₀,rfl⟩ := (ef ω n).mp nw
  have h := read r₀ t₀ n₀ rt₀ nw₀ ((rq_fn_image_l Z ZE e ei ef n₀ ω r₀).mpr fr)
  let ρ : Env M 5 := ⟨fun i => [ω,o,n₀,r₀,t₀].get i,fun _ => o⟩
  let t : Fin 5 → Term 5 := .bound
  exact (kq_zero_word_sat_l ZE.1 (image_env_l e ρ) ..).mp
    ((delta0_image_l e ei ef (kq_zero_word_delta_l ..) ρ).mp
      ((kq_zero_word_sat_l Z.1 ρ (t 0) (t 1) (t 2) (t 3) (t 4)).mpr h))

/-- 空列没有任何置位，字面像的有限图仍评价为原来的全零载荷。 -/
theorem kq_zero_eval_l {ω o F g r s z : M.Domain} {w : Fin 0 → M.Domain} (hw : M.IsOmega ω)
    (zero : Num_d 0 o) (space : Fseq_space_d I ω ω F) (map : Pf_map_d I ω F g)
    (read : ∀ r t n, Rd_entry_d r t g → M.mem n ω → Fn0_d n ω r → Kq_zero_word_d ω o n r t)
    (ws : Wt_seq_d I w s) (pack : Rs_pack_d I ω s z) : Pf_eval_d g r z := by
  intro u v uv _ p pv
  obtain_dep ⟨n,nw,fu⟩ := (space u).mp (map.function.input_mem_of_pairMember uv)
  obtain_dep ⟨_,fv,all⟩ := read u v n uv nw (fn0_of_function_l K fu)
  obtain_dep ⟨k,kn,d,_,tag⟩ := fv.1 p pv
  have eq := (fn0_function_l K fv).1.2 k d o ⟨p,tag,pv⟩ (all k kn)
  subst d
  obtain_dep ⟨a,_,ka⟩ := pack.1.1.2.1 k ((hw.isOrdinal K).transitive n nw k kn)
  have ko : Rd_entry_d k o z := by
    rcases pack.1.2 k a ka with empty | succ
    · exact (Z.1.eq_of_same_members a o (fun x => iff_of_false (empty x) (zero x))) ▸ ka
    · obtain_dep ⟨_,i,_,j,_,_,x,_,_,ix,_,_⟩ := (pack.2 k).mp ⟨a,succ,ka⟩
      obtain_dep ⟨l,_,_⟩ := (ws.entries i x).mp ix
      exact Fin.elim0 l
  obtain_dep ⟨q,code,qz⟩ := ko
  exact kpair_unique_l M Z.1 code tag ▸ qz

end YesMetaZFC.SetTheory.Pmax
end _merged_0_TemplateNormalizeZero

section _merged_1_TemplateNormalize
/-! # 所有有限元数的实际参数载荷 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 用逐点配对逐次加入绑定实数。零元时所有输入都对应唯一的空列。 -/
noncomputable def Kq_raw_d (J : kpair_convention_l.Interpretation M) (ω N : M.Domain) :
    {n : Nat} → (Fin n → M.Domain) → M.Domain → Prop
  | 0, _, r => Fn0_d ω ω r
  | _ + 1, v, r => Fn0_d ω ω r ∧ Fn0_d ω ω (v 0) ∧
      ∃ x, Kq_raw_d J ω N (fun i => v i.succ) x ∧ Rp_d J N x (v 0) r

omit Z in
theorem Kq_raw_d.real_l {ω N : M.Domain} {J : kpair_convention_l.Interpretation M}
    {n : Nat} {v : Fin n → M.Domain} {r : M.Domain} (h : Kq_raw_d J ω N v r) :
    Fn0_d ω ω r ∧ ∀ i, Fn0_d ω ω (v i) := by
  induction n generalizing r with
  | zero => exact ⟨h,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain_dep ⟨fr,h₀,x,hx,_⟩ := h
    exact ⟨fr,Fin.cases (motive := fun i => Fn0_d ω ω (v i)) h₀ (ih hx).2⟩

theorem kq_raw_decode_l {ω N r : M.Domain} (digits : Npair_d I ω N) (fr : Fn0_d ω ω r) (n : Nat) :
    ∃ v : Fin n → M.Domain, Kq_raw_d I ω N v r := by
  induction n generalizing r with
  | zero => exact ⟨Fin.elim0,fr⟩
  | succ n ih =>
    obtain_dep ⟨x,y,fx,fy,pair⟩ := rp_decode_l I Z digits (fn0_function_l K fr)
    obtain_dep ⟨v,hv⟩ := ih (fn0_of_function_l K fx)
    refine_pack ⟨Fin.cases y v,fr,?_,x,?_,?_⟩
    · exact fn0_of_function_l K fy
    · exact hv
    · exact pair

theorem kq_raw_encode_l {ω N : M.Domain} (digits : Npair_d I ω N)
    {n : Nat} (v : Fin n → M.Domain) (hv : ∀ i, Fn0_d ω ω (v i)) :
    ∃ r, Kq_raw_d I ω N v r := by
  induction n with
  | zero =>
    obtain_dep ⟨r,fn⟩ := ZF.exists_identityBijection Z I ω
    exact ⟨r,fn0_of_function_l K fn.1.1⟩
  | succ n ih =>
    obtain_dep ⟨x,hx⟩ := ih (fun i => v i.succ) (fun i => hv i.succ)
    obtain_dep ⟨r,fr,pr⟩ := rp_exists_l I Z digits (fn0_function_l K hx.real_l.1) (fn0_function_l K (hv 0))
    exact_pack ⟨r,fn0_of_function_l K fr,hv 0,x,hx,pr⟩

/-- 对给定元数在地面构造一张实际有限图。它的字面像把每个新输入
    评价为同一原模板约定下的二值载荷，包括任意新增实数列。 -/
theorem kq_normalize_l {ω L J N o F : M.Domain} (hw : M.IsOmega ω) (zero : Num_d 0 o)
    (prod : M.IsCartesianProduct I L ω ω) (digits : Npair_d I ω N)
    (fnJ : M.IsSetFunctionFromTo I J L ω)
    (table : ∀ i j k, Kq_pair_d L J i j k ↔ M.mem i ω ∧ M.mem j ω ∧ Oc_pair_d I i j k)
    (space : Fseq_space_d I ω ω F) (n : Nat) :
    ∃ g, Pf_map_d I ω F g ∧
      ∀ (E : Structure.{u}) (ZE : E.Models ZF) (e : M.Domain → E.Domain), Function.Injective e →
        (∀ a y, E.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y) →
        ∀ {B}, Baire_d (kp_pair_l (ZF.modelsKP ZE)) (e ω) B →
        ∀ (v : Fin n → E.Domain) r, Kq_raw_d (kp_pair_l (ZF.modelsKP ZE)) (e ω) (e N) v r →
          ∃ s b, Wt_seq_d (kp_pair_l (ZF.modelsKP ZE)) v s ∧ E.mem b B ∧
            Rs_pack_d (kp_pair_l (ZF.modelsKP ZE)) (e ω) s b ∧ Pf_eval_d (e g) r b := by
  have ow := num_mem_l Z.1 hw zero
  obtain_dep ⟨j,hj,readj⟩ := kq_join_graph_l Z (N := N) hw ow table space
  induction n with
  | zero =>
    obtain_dep ⟨g,hg,read⟩ := kq_zero_graph_l Z ow space
    refine ⟨g,hg,?_⟩
    intro E ZE e ei ef B ba v r raw
    let K' := ZF.modelsKP ZE
    let I' := kp_pair_l K'
    have zero' : Num_d 0 (e o) := fun x h => by
      obtain_dep ⟨a,ha,_⟩ := (ef o x).mp h
      exact zero a ha
    have space' := image_fseq_l Z ZE e ei ef hw ba.1 space
    obtain_dep ⟨map',read'⟩ := kq_zero_graph_image_l Z ZE e ei ef hg read
    obtain_dep ⟨s,ws⟩ := wt_seq_exists_l I' K' v
    obtain_dep ⟨b,bB,pack,_⟩ := rs_pack_exists_l ZE ba (num_mem_l ZE.1 ba.1 zero')
      (ws.function_l I' K' zero' (fun i => Fin.elim0 i))
    exact_pack ⟨s,b,ws,bB,pack,kq_zero_eval_l ZE ba.1 zero' space' map' read' ws pack⟩
  | succ n ih =>
    obtain_dep ⟨g,hg,eval⟩ := ih
    obtain_dep ⟨h,hm,read⟩ := kq_norm_step_graph_l Z prod digits space hg hj
    refine ⟨h,hm,?_⟩
    intro E ZE e ei ef B ba v r raw
    let K' := ZF.modelsKP ZE
    let I' := kp_pair_l K'
    have zero' : Num_d 0 (e o) := fun x h => by
      obtain_dep ⟨a,ha,_⟩ := (ef o x).mp h
      exact zero a ha
    have prod' := image_product_l (hEN := ZE.1) (hPN := KP.exists_pair K') e ei ef prod
    have digits' := kq_digits_image_l Z ZE e ei ef digits
    have table' := kq_pair_table_image_l Z ZE e ei ef hw prod fnJ table
    have space' := image_fseq_l Z ZE e ei ef hw ba.1 space
    obtain_dep ⟨map',read'⟩ := kq_norm_step_image_l Z ZE e ei ef hm read
    obtain_dep ⟨j',jr'⟩ := kq_join_graph_image_l Z ZE e ei ef hj readj
    obtain_dep ⟨fr,fy,x,rx,pair⟩ := raw
    obtain_dep ⟨s,b,ws,bB,pack,ev⟩ := eval E ZE e ei ef ba (fun i => v i.succ) x rx
    obtain_dep ⟨a,na⟩ := num_exists_l K' n
    have fS := ws.function_l I' K' na (fun i => (ba.2 (v i.succ)).mpr (fn0_function_l K' (rx.real_l.2 i)))
    have yB := (ba.2 (v 0)).mpr (fn0_function_l K' fy)
    obtain_dep ⟨c,t,cw,ac,fT,cons⟩ := cons_exists_l I' ZE ba.1 zero' yB (num_mem_l ZE.1 ba.1 na) fS
    have wt := kq_cons_read_l ZE zero' na ws
      ⟨fn0_of_function_l K' fS,fn0_of_function_l K' fT,ac,yB,(cons.2 (e o) (v 0)).mpr (.inl ⟨rfl,rfl⟩),
        fun i _ j _ ij x _ ix => (cons.2 j x).mpr (.inr ⟨i,ix,ij⟩)⟩
    have eq : Fin.cases (v 0) (fun i => v i.succ) = v := funext (Fin.cases rfl (fun _ => rfl))
    obtain_dep ⟨z,zB,joined,_⟩ := rs_pack_exists_l ZE ba cw fT
    obtain_dep ⟨q,fq,pq⟩ := rp_exists_l I' ZE digits' (fn0_function_l K' pack.1.1) (fn0_function_l K' fy)
    have ev' := kq_join_eval_l ZE ba.1 zero' prod' digits' table' space' j' jr'
      (fn0_of_function_l K' fq) fy pq cons pack joined
    exact_pack ⟨t,z,eq ▸ wt,zB,joined,kq_norm_step_eval_l ZE space' prod' digits' map' read' pair pq ev ev'⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_TemplateNormalize
