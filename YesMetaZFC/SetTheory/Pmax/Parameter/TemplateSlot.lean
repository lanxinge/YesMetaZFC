import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateNormalize

/-! # 实际逐点配对码的选槽函数图 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 对一个字母表上的逐项映射，实际有限前缀图及其字面像都计算同一复合。 -/
theorem kq_letter_prefix_l {ω F f : M.Domain} (space : Fseq_space_d I ω ω F)
    (ff : M.IsSetFunctionFromTo I f ω ω) :
    ∃ g, Pf_map_d I ω F g ∧
      ∀ (E : Structure.{v}) (ZE : E.Models ZF) (e : M.Domain → E.Domain), Function.Injective e →
        (∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x) →
        ∀ x y, Fseq_recode_d (kp_pair_l (ZF.modelsKP ZE)) (e f) x y → Pf_eval_d (e g) x y := by
  let ρ : Env M 1 := ⟨fun _ => f,fun _ => f⟩
  let φ : BinarySchema 1 := {code := closedₛ fseq_recode_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 1) .newest}
  have sat s t : φ.denote ρ s t ↔ Fseq_recode_d I f s t := readₛ fseq_recode_sat_l I ..
  obtain_dep ⟨g,fg,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := F) (target := F)
    (fun s sF => by
      obtain_dep ⟨n,nw,fs⟩ := (space s).mp sF
      obtain_dep ⟨t,ft,h⟩ := ZF.fseq_compose_l I Z ff fs
      exact ⟨t,(sat s t).mpr h⟩)
    (fun s _ t t' h h' => ((sat s t).mp h).unique_l I Z.1 ((sat s t').mp h'))
    (fun s t sF h => by
      obtain_dep ⟨n,nw,fs⟩ := (space s).mp sF
      exact (space t).mpr ⟨n,nw,((sat s t).mp h).function_l I Z ff fs⟩)
  have law {s t} (st : Rd_entry_d s t g) := (sat s t).mp ((read s t).mp st).2
  refine ⟨g,⟨fg,fun s t n st _ fs => fn0_of_function_l K ((law st).function_l I Z ff (fn0_function_l K fs)),
    fun s t u v st uv su => (law st).mono_l I (law uv) su⟩,?_⟩
  intro E ZE e ei ef x y rec u v uv ux
  obtain_dep ⟨s,t,st,rfl,rfl⟩ := (image_entries_l e ef fg.1.1 u v).mp uv
  obtain_dep ⟨n,_,fs⟩ := (space s).mp (fg.input_mem_of_pairMember st)
  exact (image_fseq_recode_l Z ZE e ei ef ff fs (law st)).mono_l (kp_pair_l (ZF.modelsKP ZE)) rec ux

private theorem kq_digit_columns_l {ω N : M.Domain} (digits : Npair_d I ω N) :
    ∃ f g, M.IsSetFunctionFromTo I f ω ω ∧ M.IsSetFunctionFromTo I g ω ω ∧
      ∀ a b k, Np_d I N a b k → Rd_entry_d k a f ∧ Rd_entry_d k b g := by
  obtain_dep ⟨P,prod⟩ := ZF.exists_cartesianProduct Z I ω ω
  obtain_dep ⟨d,fd,read⟩ := np_decode_function_l Z digits prod
  obtain_dep ⟨l,r,fl,fr,cols⟩ := cl_pair_maps_l Z prod
  obtain_dep ⟨f,ff,hf⟩ := ZF.fseq_compose_l I Z fl fd
  obtain_dep ⟨g,fg,hg⟩ := ZF.fseq_compose_l I Z fr fd
  refine ⟨f,g,ff,fg,fun a b k ab => ?_⟩
  have ⟨aw,bw,kw⟩ := np_type_l I digits ab
  obtain_dep ⟨p,tag⟩ := (I).total a b
  have kp := (read k p).mpr ⟨kw,a,b,aw,bw,ab,tag⟩
  obtain_dep ⟨la,rb⟩ := cols p a b (fd.output_mem_of_pairMember kp) tag
  exact ⟨(hf.2 k a).mpr ⟨p,kp,la⟩,(hg.2 k b).mpr ⟨p,kp,rb⟩⟩

private theorem kq_digit_columns_image_l {E : Structure.{v}} (ZE : E.Models ZF)
    (e : M.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {ω N f g : M.Domain} (digits : Npair_d I ω N)
    (read : ∀ a b k, Np_d I N a b k → Rd_entry_d k a f ∧ Rd_entry_d k b g) :
    ∀ a b k, Np_d (kp_pair_l (ZF.modelsKP ZE)) (e N) a b k →
      Rd_entry_d k a (e f) ∧ Rd_entry_d k b (e g) := by
  let J := kp_pair_l (ZF.modelsKP ZE)
  have digits' := kq_digits_image_l Z ZE e ei ef digits
  intro a b k ab
  obtain ⟨k₀,kw,rfl⟩ := (ef ω k).mp (np_type_l J digits' ab).2.2
  obtain_dep ⟨a₀,b₀,aw,bw,h⟩ := np_surj_l I digits kw
  obtain_dep ⟨p,tag,pk⟩ := h
  have h' : Np_d J (e N) (e a₀) (e b₀) (e k₀) :=
    ⟨e p,image_kpair_l e ef tag,(image_entry_iff_l e ei ef (KP.exists_pair K) ZE.1 p k₀ N).mp pk⟩
  obtain ⟨rfl,rfl⟩ := np_injective_l J digits' ab h'
  have r := read a₀ b₀ k₀ ⟨p,tag,pk⟩
  exact ⟨(image_entry_iff_l e ei ef (KP.exists_pair K) ZE.1 k₀ a₀ f).mp r.1,
    (image_entry_iff_l e ei ef (KP.exists_pair K) ZE.1 k₀ b₀ g).mp r.2⟩

private theorem kq_columns_recode_l {ω N f g x y r : M.Domain} (digits : Npair_d I ω N)
    (ff : M.IsSetFunctionFromTo I f ω ω) (fg : M.IsSetFunctionFromTo I g ω ω)
    (table : ∀ a b k, Np_d I N a b k → Rd_entry_d k a f ∧ Rd_entry_d k b g)
    (fx : Fn0_d ω ω x) (fy : Fn0_d ω ω y) (rp : Rp_d I N x y r) :
    Fseq_recode_d I f r x ∧ Fseq_recode_d I g r y := by
  refine ⟨⟨(fn0_function_l K fx).1.1,fun i a => ⟨?_,?_⟩⟩,
    ⟨(fn0_function_l K fy).1.1,fun i b => ⟨?_,?_⟩⟩⟩
  · intro ia
    obtain_dep ⟨b,bw,ib⟩ := fy.2.1 i (fx.bound_l ia).1
    obtain_dep ⟨c,_,ab⟩ := np_total_l I digits (fx.bound_l ia).2 bw
    exact ⟨c,(rp.2 i c).mpr ⟨a,b,ia,ib,ab⟩,(table a b c ab).1⟩
  · rintro ⟨c,ic,ca⟩
    obtain_dep ⟨a',b,ia,ib,ab⟩ := (rp.2 i c).mp ic
    exact ff.1.2 c a' a (table a' b c ab).1 ca ▸ ia
  · intro ib
    obtain_dep ⟨a,aw,ia⟩ := fx.2.1 i (fy.bound_l ib).1
    obtain_dep ⟨c,_,ab⟩ := np_total_l I digits aw (fy.bound_l ib).2
    exact ⟨c,(rp.2 i c).mpr ⟨a,b,ia,ib,ab⟩,(table a b c ab).2⟩
  · rintro ⟨c,ic,cb⟩
    obtain_dep ⟨a,b',ia,ib,ab⟩ := (rp.2 i c).mp ic
    exact fg.1.2 c b' b (table a b' c ab).2 cb ▸ ib

/-- 选槽是 ℕ 上的实际逐项函数，其字面像直接读取任意新参数列的指定实数。 -/
theorem kq_slot_l {ω N : M.Domain} (digits : Npair_d I ω N) {n : Nat} (i : Fin n) :
    ∃ f, M.IsSetFunctionFromTo I f ω ω ∧
      ∀ (E : Structure.{v}) (ZE : E.Models ZF) (e : M.Domain → E.Domain), Function.Injective e →
        (∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x) →
        ∀ (w : Fin n → E.Domain) x, Kq_raw_d (kp_pair_l (ZF.modelsKP ZE)) (e ω) (e N) w x →
          Fseq_recode_d (kp_pair_l (ZF.modelsKP ZE)) (e f) x (w i) := by
  obtain_dep ⟨l,r,fl,fr,table⟩ := kq_digit_columns_l Z digits
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have split (E : Structure.{v}) (ZE : E.Models ZF) (e : M.Domain → E.Domain) (ei : Function.Injective e)
        (ef : ∀ a z, E.mem z (e a) ↔ ∃ b, M.mem b a ∧ e b = z)
        {x y z : E.Domain} (fx : Fn0_d (e ω) (e ω) x) (fy : Fn0_d (e ω) (e ω) y)
        (p : Rp_d (kp_pair_l (ZF.modelsKP ZE)) (e N) x y z) :
        Fseq_recode_d (kp_pair_l (ZF.modelsKP ZE)) (e l) z x ∧
          Fseq_recode_d (kp_pair_l (ZF.modelsKP ZE)) (e r) z y :=
      kq_columns_recode_l ZE (kq_digits_image_l Z ZE e ei ef digits)
        (image_function_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) e ei ef fl)
        (image_function_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) e ei ef fr)
        (kq_digit_columns_image_l Z ZE e ei ef digits table) fx fy p
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨r,fr,?_⟩
      intro E ZE e ei ef w z raw
      obtain_dep ⟨_,fy,x,hx,p⟩ := raw
      exact (split E ZE e ei ef hx.real_l.1 fy p).2
    · obtain_dep ⟨f,ff,read⟩ := ih j
      obtain_dep ⟨g,fg,chart⟩ := ZF.fseq_compose_l I Z ff fl
      refine ⟨g,fg,?_⟩
      intro E ZE e ei ef w z raw
      obtain_dep ⟨_,fy,x,hx,p⟩ := raw
      have left := (split E ZE e ei ef hx.real_l.1 fy p).1
      have tail := read E ZE e ei ef (fun i => w i.succ) x hx
      have cmp := image_fseq_recode_l Z ZE e ei ef ff fl chart
      refine ⟨tail.1,fun k a => (tail.2 k a).trans ⟨?_,?_⟩⟩
      · rintro ⟨b,kb,ba⟩
        obtain_dep ⟨c,kc,cb⟩ := (left.2 k b).mp kb
        exact ⟨c,kc,(cmp.2 c a).mpr ⟨b,cb,ba⟩⟩
      · rintro ⟨c,kc,ca⟩
        obtain_dep ⟨b,cb,ba⟩ := (cmp.2 c a).mp ca
        exact ⟨b,(left.2 k b).mpr ⟨c,kc,cb⟩,ba⟩

end YesMetaZFC.SetTheory.Pmax
