import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateJoinImage
import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateSequence

/-! # 零元参数列的实际前缀重编 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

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
  obtain ⟨g,fn,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := F) (target := F)
    (fun r rF => by
      obtain ⟨n,nw,fr⟩ := (space r).mp rF
      obtain ⟨t,ft,h⟩ := ZF.exists_constantFunction Z I (source := n) ow
      exact ⟨t,(sat r t).mpr ⟨n,nw,fn0_of_function_l K fr,fn0_of_function_l K ft,
        fun k kn => (h k o).mpr ⟨kn,rfl⟩⟩⟩)
    (fun r _ t t' h h' => by
      obtain ⟨n,_,fr,ft,read⟩ := (sat r t).mp h
      obtain ⟨m,_,fr',ft',read'⟩ := (sat r t').mp h'
      have eq := (fn0_function_l K fr').2.1.eq Z.1 (fn0_function_l K fr).2.1
      subst m
      exact (fn0_function_l K ft).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K ft').1.1
        (fun k a => ⟨fun ka => (fn0_function_l K ft).1.2 k o a (read k (ft.bound_l ka).1) ka ▸ read' k (ft.bound_l ka).1,
          fun ka => (fn0_function_l K ft').1.2 k o a (read' k (ft'.bound_l ka).1) ka ▸ read k (ft'.bound_l ka).1⟩))
    (fun r t _ h => by
      obtain ⟨n,nw,_,ft,_⟩ := (sat r t).mp h
      exact (space t).mpr ⟨n,nw,fn0_function_l K ft⟩)
  have read r t n (rt : Rd_entry_d r t g) (_ : M.mem n ω) (fr : Fn0_d n ω r) :
      Kq_zero_word_d ω o n r t := by
    obtain ⟨m,_,cert⟩ := (sat r t).mp ((graph r t).mp rt).2
    have eq := (fn0_function_l K cert.1).2.1.eq Z.1 (fn0_function_l K fr).2.1
    exact eq ▸ cert
  refine ⟨g,⟨fn,fun r t n rt nw fr => (read r t n rt nw fr).2.1,?_⟩,read⟩
  intro r t r' t' rt rt' inc
  obtain ⟨n,nw,fr⟩ := (space r).mp (fn.input_mem_of_pairMember rt)
  obtain ⟨m,mw,fr'⟩ := (space r').mp (fn.input_mem_of_pairMember rt')
  obtain ⟨_,ft,h⟩ := read r t n rt nw (fn0_of_function_l K fr)
  obtain ⟨_,_,h'⟩ := read r' t' m rt' mw (fn0_of_function_l K fr')
  intro p pt
  obtain ⟨k,kn,a,_,code⟩ := ft.1 p pt
  have ka : Rd_entry_d k a t := ⟨p,code,pt⟩
  have km : M.mem k m := by
    obtain ⟨b,_,kb⟩ := fr.2.2 k kn
    obtain ⟨q,tag,qr⟩ := kb
    exact fr'.input_mem_of_pairMember ⟨q,tag,inc q qr⟩
  have eq := (fn0_function_l K ft).1.2 k a o ka (h k kn)
  subst a
  obtain ⟨q,tag,qt⟩ := h' k km
  exact kpair_unique_l M Z.1 tag code ▸ qt

theorem kq_zero_graph_image_l {E : Structure.{v}} (ZE : E.Models ZF)
    (e : M.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, E.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {ω o F g : M.Domain} (map : Pf_map_d I ω F g)
    (read : ∀ r t n, Rd_entry_d r t g → M.mem n ω → Fn0_d n ω r → Kq_zero_word_d ω o n r t) :
    Pf_map_d (kp_pair_l (ZF.modelsKP ZE)) (e ω) (e F) (e g) ∧
      ∀ r t n, Rd_entry_d r t (e g) → E.mem n (e ω) → Fn0_d n (e ω) r → Kq_zero_word_d (e ω) (e o) n r t := by
  refine ⟨pf_map_image_l Z ZE e ei ef map,fun r t n rt nw fr => ?_⟩
  obtain ⟨r₀,t₀,rt₀,rfl,rfl⟩ := (image_entries_l e ef map.function.1.1 r t).mp rt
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
  obtain ⟨n,nw,fu⟩ := (space u).mp (map.function.input_mem_of_pairMember uv)
  obtain ⟨_,fv,all⟩ := read u v n uv nw (fn0_of_function_l K fu)
  obtain ⟨k,kn,d,_,tag⟩ := fv.1 p pv
  have eq := (fn0_function_l K fv).1.2 k d o ⟨p,tag,pv⟩ (all k kn)
  subst d
  obtain ⟨a,_,ka⟩ := pack.1.1.2.1 k ((hw.isOrdinal K).transitive n nw k kn)
  have ko : Rd_entry_d k o z := by
    rcases pack.1.2 k a ka with empty | succ
    · exact (Z.1.eq_of_same_members a o (fun x => iff_of_false (empty x) (zero x))) ▸ ka
    · obtain ⟨_,i,_,j,_,_,x,_,_,ix,_,_⟩ := (pack.2 k).mp ⟨a,succ,ka⟩
      obtain ⟨l,_,_⟩ := (ws.entries i x).mp ix
      exact Fin.elim0 l
  obtain ⟨q,code,qz⟩ := ko
  exact kpair_unique_l M Z.1 code tag ▸ qz

end YesMetaZFC.SetTheory.Pmax
