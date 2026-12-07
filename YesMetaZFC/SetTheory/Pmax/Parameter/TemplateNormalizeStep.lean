import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateJoinImage

/-! # 逐点配对下的实际有限参数重编 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}}

set_predicate Kq_pair_word_d / kq_pair_word_m (ω L N n x y r) in M :=
  ⟪Fn0_d(n,ω,x) ∧ Fn0_d(n,ω,y) ∧ Fn0_d(n,ω,r) ∧ ∀ i ∈ n, ∀ d ∈ ω,
    rd_entry0_sat_l(i,d,r) ↔ ∃ a ∈ ω, ∃ b ∈ ω,
      rd_entry0_sat_l(i,a,x) ∧ rd_entry0_sat_l(i,b,y) ∧ Kq_pair_d(L,N,a,b,d)⟫

theorem kq_pair_word_delta_l {n} (ω L N d x y r : Term n) : (kq_pair_word_m ω L N d x y r).IsDelta0 :=
  .conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) (.conj (fn0_delta_l ..) (.forallMem _ (.forallMem _
    (.iff (rd_entry0_delta_l ..) (.existsMem _ (.existsMem _
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (kq_pair_delta_l ..))))))))))

set_predicate Kq_norm_step_d / kq_norm_step_m (ω L N F g j n r t) in M :=
  ⟪∃ x ∈ F, ∃ y ∈ F, ∃ b ∈ F, ∃ q ∈ F, Kq_pair_word_d(ω,L,N,n,x,y,r) ∧
    rd_entry0_sat_l(x,b,g) ∧ Kq_pair_word_d(ω,L,N,n,b,y,q) ∧ rd_entry0_sat_l(q,t,j)⟫

theorem kq_norm_step_delta_l {d} (ω L N F g j n r t : Term d) : (kq_norm_step_m ω L N F g j n r t).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (kq_pair_word_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (.conj (kq_pair_word_delta_l ..) (rd_entry0_delta_l ..)))))))

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem kq_pair_word_iff_l {ω L N n x y r : M.Domain}
    (prod : M.IsCartesianProduct I L ω ω) (digits : Npair_d I ω N) :
    Kq_pair_word_d ω L N n x y r ↔ Fn0_d n ω x ∧ Fn0_d n ω y ∧ Fn0_d n ω r ∧ Rp_d I N x y r := by
  have digit a b d := kq_digit_iff_l Z (a := a) (b := b) (d := d) prod digits
  constructor
  · rintro ⟨fx,fy,fr,h⟩
    refine ⟨fx,fy,fr,(fn0_function_l K fr).1.1,fun i d => ⟨?_,?_⟩⟩
    · intro id
      obtain ⟨in₀,dw⟩ := fr.bound_l id
      obtain_dep ⟨a,_,b,_,ia,ib,ab⟩ := (h i in₀ d dw).mp id
      exact ⟨a,b,ia,ib,(digit a b d).mp ab⟩
    · rintro ⟨a,b,ia,ib,ab⟩
      exact (h i (fx.bound_l ia).1 d (np_type_l I digits ab).2.2).mpr
        ⟨a,(fx.bound_l ia).2,b,(fy.bound_l ib).2,ia,ib,(digit a b d).mpr ab⟩
  · rintro ⟨fx,fy,fr,h⟩
    refine ⟨fx,fy,fr,fun i _ d _ => (h.2 i d).trans ⟨?_,?_⟩⟩
    · rintro ⟨a,b,ia,ib,ab⟩
      exact_pack ⟨a,(fx.bound_l ia).2,b,(fy.bound_l ib).2,ia,ib,(digit a b d).mpr ab⟩
    · rintro ⟨a,_,b,_,ia,ib,ab⟩
      exact ⟨a,b,ia,ib,(digit a b d).mp ab⟩

/-- 先重编左分量，保留右分量，随后读第二张前缀图。整个合成在实际有限词上构造。 -/
theorem kq_norm_step_graph_l {ω L N F g j : M.Domain}
    (prod : M.IsCartesianProduct I L ω ω) (digits : Npair_d I ω N) (space : Fseq_space_d I ω ω F)
    (hg : Pf_map_d I ω F g) (hj : Pf_map_d I ω F j) :
    ∃ h, Pf_map_d I ω F h ∧ ∀ r t n, Rd_entry_d r t h → M.mem n ω → Fn0_d n ω r →
      Kq_norm_step_d ω L N F g j n r t := by
  let ρ : Env M 6 := ⟨fun i => [ω,L,N,F,g,j].get i,fun _ => F⟩
  let φ : BinarySchema 6 := {code := closedₛ (Formula.existsMem (.bound 2) (kq_norm_step_m (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) .newest (.bound 2) (.bound 1)))}
  have sat r t : φ.denote ρ r t ↔ ∃ n, M.mem n ω ∧ Kq_norm_step_d ω L N F g j n r t := by
    apply (BinarySchema.read_open _ _ ρ r t).trans
    exact (Formula.satisfies_existsMem_iff ..).trans (exists_congr fun n => and_congr_right fun _ =>
      kq_norm_step_sat_l Z.1 (((ρ.push r).push t).push n) ..)
  have decode {n x y r} := kq_pair_word_iff_l Z (n := n) (x := x) (y := y) (r := r) prod digits
  have length {n r t} (nw : M.mem n ω) (h : Kq_norm_step_d ω L N F g j n r t) : Fn0_d n ω t := by
    obtain_dep ⟨x,_,y,_,b,_,q,_,hr,xb,hq,qt⟩ := h
    exact hj.length q t n qt nw (decode.mp hq).2.2.1
  obtain_dep ⟨h,fn,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := F) (target := F)
    (fun r rF => by
      obtain_dep ⟨n,nw,fr⟩ := (space r).mp rF
      obtain_dep ⟨x,y,fx,fy,rp⟩ := rp_decode_l I Z digits fr
      have xF := (space x).mpr ⟨n,nw,fx⟩
      obtain_dep ⟨b,bF,xb⟩ := hg.function.2.2 x xF
      have fb := hg.length x b n xb nw (fn0_of_function_l K fx)
      obtain_dep ⟨q,fq,pair⟩ := rp_exists_l I Z digits (fn0_function_l K fb) fy
      have qF := (space q).mpr ⟨n,nw,fq⟩
      obtain_dep ⟨t,_,qt⟩ := hj.function.2.2 q qF
      exact ⟨t,(sat r t).mpr ⟨n,nw,x,xF,y,(space y).mpr ⟨n,nw,fy⟩,b,bF,q,qF,
        decode.mpr ⟨fn0_of_function_l K fx,fn0_of_function_l K fy,fn0_of_function_l K fr,rp⟩,xb,
        decode.mpr ⟨fb,fn0_of_function_l K fy,fn0_of_function_l K fq,pair⟩,qt⟩⟩)
    (fun r _ t t' ht ht' => by
      obtain_dep ⟨n,_,x,_,y,_,b,_,q,_,hr,xb,hq,qt⟩ := (sat r t).mp ht
      obtain_dep ⟨m,_,x',_,y',_,b',_,q',_,hr',xb',hq',qt'⟩ := (sat r t').mp ht'
      obtain_dep ⟨fx,fy,fr,rp⟩ := decode.mp hr
      obtain_dep ⟨fx',fy',fr',rp'⟩ := decode.mp hr'
      have eq := (fn0_function_l K fr').2.1.eq Z.1 (fn0_function_l K fr).2.1
      subst m
      obtain_dep ⟨ex,ey⟩ := rp_injective_l I Z.1 digits (fn0_function_l K fx) (fn0_function_l K fy)
        (fn0_function_l K fx') (fn0_function_l K fy') rp rp'
      subst x' y'
      have eq := hg.function.1.2 x b b' xb xb'
      subst b'
      have eq := rp_unique_l I Z.1 (decode.mp hq).2.2.2 (decode.mp hq').2.2.2
      subst q'
      exact hj.function.1.2 q t t' qt qt')
    (fun r t _ ht => by
      obtain_dep ⟨n,nw,h⟩ := (sat r t).mp ht
      exact (space t).mpr ⟨n,nw,fn0_function_l K (length nw h)⟩)
  have read r t n (rt : Rd_entry_d r t h) (_ : M.mem n ω) (fr : Fn0_d n ω r) :
      Kq_norm_step_d ω L N F g j n r t := by
    obtain_dep ⟨m,_,cert⟩ := (sat r t).mp ((graph r t).mp rt).2
    have eq : m = n := by
      obtain_dep ⟨x,_,y,_,b,_,q,_,pair,_,_,_⟩ := cert
      exact (fn0_function_l K (decode.mp pair).2.2.1).2.1.eq Z.1 (fn0_function_l K fr).2.1
    exact eq ▸ cert
  refine ⟨h,⟨fn,fun r t n rt nw fr => length nw (read r t n rt nw fr),?_⟩,read⟩
  intro r t r' t' rt rt' inc
  obtain_dep ⟨n,nw,fr⟩ := (space r).mp (fn.input_mem_of_pairMember rt)
  obtain_dep ⟨m,mw,fr'⟩ := (space r').mp (fn.input_mem_of_pairMember rt')
  obtain_dep ⟨x,_,y,_,b,_,q,_,hr,xb,hq,qt⟩ := read r t n rt nw (fn0_of_function_l K fr)
  obtain_dep ⟨x',_,y',_,b',_,q',_,hr',xb',hq',qt'⟩ := read r' t' m rt' mw (fn0_of_function_l K fr')
  obtain_dep ⟨fx,fy,_,rp⟩ := decode.mp hr
  obtain_dep ⟨fb,_,_,pair⟩ := decode.mp hq
  have ⟨xs,ys⟩ := (rp_subset_l I digits (fn0_function_l K fx) (fn0_function_l K fy) rp (decode.mp hr').2.2.2).mp inc
  exact hj.mono q t q' t' qt qt' ((rp_subset_l I digits (fn0_function_l K fb) (fn0_function_l K fy)
    pair (decode.mp hq').2.2.2).mpr ⟨hg.mono x b x' b' xb xb' xs,ys⟩)

/-- 有限图的同长成分在新实数上保持配对、左分量评价及随后评价。 -/
theorem kq_norm_step_eval_l {ω L N F g j h r x y b q t : M.Domain}
    (space : Fseq_space_d I ω ω F) (prod : M.IsCartesianProduct I L ω ω) (digits : Npair_d I ω N)
    (hm : Pf_map_d I ω F h)
    (read : ∀ r t n, Rd_entry_d r t h → M.mem n ω → Fn0_d n ω r → Kq_norm_step_d ω L N F g j n r t)
    (rp : Rp_d I N x y r) (pair : Rp_d I N b y q) (ev : Pf_eval_d g x b) (join : Pf_eval_d j q t) :
    Pf_eval_d h r t := by
  intro u v uv ur
  obtain_dep ⟨n,nw,fu⟩ := (space u).mp (hm.function.input_mem_of_pairMember uv)
  obtain_dep ⟨x',_,y',_,b',_,q',_,up,xb,qp,qt⟩ := read u v n uv nw (fn0_of_function_l K fu)
  obtain_dep ⟨fx,fy,_,rp'⟩ := (kq_pair_word_iff_l Z prod digits).mp up
  obtain_dep ⟨fb,_,_,pair'⟩ := (kq_pair_word_iff_l Z prod digits).mp qp
  obtain_dep ⟨xx,yy⟩ := (rp_subset_l I digits (fn0_function_l K fx) (fn0_function_l K fy) rp' rp).mp ur
  exact join q' v qt ((rp_subset_l I digits (fn0_function_l K fb) (fn0_function_l K fy) pair' pair).mpr
    ⟨ev x' b' xb xx,yy⟩)

theorem kq_norm_step_image_l {E : Structure.{v}} (ZE : E.Models ZF)
    (e : M.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, E.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {ω L N F g j h : M.Domain} (hm : Pf_map_d I ω F h)
    (read : ∀ r t n, Rd_entry_d r t h → M.mem n ω → Fn0_d n ω r → Kq_norm_step_d ω L N F g j n r t) :
    Pf_map_d (kp_pair_l (ZF.modelsKP ZE)) (e ω) (e F) (e h) ∧
      ∀ r t n, Rd_entry_d r t (e h) → E.mem n (e ω) → Fn0_d n (e ω) r →
        Kq_norm_step_d (e ω) (e L) (e N) (e F) (e g) (e j) n r t := by
  refine ⟨pf_map_image_l Z ZE e ei ef hm,fun r t n rt nw fr => ?_⟩
  obtain_dep ⟨r₀,t₀,rt₀,rfl,rfl⟩ := (image_entries_l e ef hm.function.1.1 r t).mp rt
  obtain ⟨n₀,nw₀,rfl⟩ := (ef ω n).mp nw
  have h := read r₀ t₀ n₀ rt₀ nw₀ ((rq_fn_image_l Z ZE e ei ef n₀ ω r₀).mpr fr)
  let ρ : Env M 9 := ⟨fun i => [ω,L,N,F,g,j,n₀,r₀,t₀].get i,fun _ => ω⟩
  let t : Fin 9 → Term 9 := .bound
  exact (kq_norm_step_sat_l ZE.1 (image_env_l e ρ) ..).mp
    ((delta0_image_l e ei ef (kq_norm_step_delta_l ..) ρ).mp
      ((kq_norm_step_sat_l Z.1 ρ (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6) (t 7) (t 8)).mpr h))

end YesMetaZFC.SetTheory.Pmax
