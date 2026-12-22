import YesMetaZFC.Model.SetTheory.Internal.QuotientProgram

/-! # 名字程序的单行构造

原子行直接实例化固定公式。或非行先后扩充同一前缀。
存在行在旧槽位量化，并在量词内检查名字合法性。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
variable {ω X R E Y S D J b s h n F r f g m G t H c e i j x y p q a : M.Domain}

variable (Z : M.Models ZF) (hw : M.IsOmega ω)
    (sx : Smdl_d I c X R) (sy : Smdl_d I e Y S)
local_alias "U" => smdl_structure_l I (R := R) sx.2.1
local_alias "V" => smdl_structure_l I (R := S) sy.2.1
variable {l : Nat} {σ : Env V l} {v : Fin l → M.Domain}
    (space : M.IsFunctionSpace I D ω Y) (sw : M.mem s ω)
    (par : ∀ u, M.mem (v u) s ∧ ¬ M.mem (v u) b ∧ M.PairMember I (v u) (σ.bound u).val h)

include Z hw

theoremₛ Sq_compile_d.nor_l {a} (prog : Sfm_d I ω n F) (ra : M.PairMember I r a F)
    (op : Sop_d I 2 a i j) (p₀ : Sq_compile_d I ω X R E Y S D J b s h n F i)
    (p₁ : Sq_compile_d I ω X R E Y S D J b s h n F j) :
    Sq_compile_d I ω X R E Y S D J b s h n F r := by
  intro m G base
  obtain_dep ⟨m₀,G₀,t₀,h₀,read₀⟩ := p₀ m G base
  obtain_dep ⟨m₁,G₁,t₁,h₁,read₁⟩ := p₁ m₀ G₀ h₀.program
  obtain_dep ⟨m₂,G₂,t₂,h₂,gate⟩ := sfm_nor_l I Z hw h₁.program (h₁.span t₀ h₀.root) h₁.root
  obtain_dep ⟨T,ev⟩ := seval_exists_l I Z X R E F prog.2.1.1
  refine ⟨m₂,G₂,t₂,(h₀.comp I h₁).comp I h₂,fun f fe g gd rel keep => ?_⟩
  exact (gate Y S D g gd).trans ((not_congr (or_congr
    ((h₁.sat_l I Z h₀.program h₀.root Y S D g).symm.trans (read₀ f fe g gd rel keep))
    (read₁ f fe g gd rel keep))).trans (ssat_nor_l I Z prog ev ra op fe).symm)

include space sw par

theoremₛ sq_binary_l (φ : BinarySchema l) (is' : M.mem i s) (js : M.mem j s) (base : Sfm_d I ω m G) :
    ∃ m' H t, Sbuild_d I ω m G m' H t ∧ ∀ g, M.mem g D → Sq_keep_d I b s h g →
      ∀ p q : V.Domain, M.PairMember I i p.val g → M.PairMember I j q.val g →
        (Ssat_d I Y S D H m' t g ↔ φ.denote σ p q) := by
  let w := (Fin.cases j (Fin.cases i v) : Fin (l+2) → M.Domain)
  obtain_dep ⟨m',H,t,ext,read⟩ := sfm_template_l I Z hw base φ.code.erase φ.code.closed w sw
    (Fin.cases js (Fin.cases is' (fun u => (par u).1)))
  refine ⟨m',H,t,ext,fun g gd keep p q ip jq => ?_⟩
  exact (read Y S sy.2.1 D space g gd ((σ.push p).push q)
    (Fin.cases jq (Fin.cases ip (fun u =>
      keep _ (par u).1 (par u).2.1 _ (par u).2.2)))).trans (BinarySchema.denote_iff φ σ p q).symm

theoremₛ sq_unary_l (φ : UnarySchema l) (is' : M.mem i s) (base : Sfm_d I ω m G) :
    ∃ m' H t, Sbuild_d I ω m G m' H t ∧ ∀ g, M.mem g D → Sq_keep_d I b s h g →
      ∀ p : V.Domain, M.PairMember I i p.val g → (Ssat_d I Y S D H m' t g ↔ φ.denote σ p) := by
  obtain_dep ⟨m',H,t,ext,read⟩ := sfm_template_l I Z hw base φ.code.erase φ.code.closed (Fin.cases i v) sw
    (Fin.cases is' (fun u => (par u).1))
  refine ⟨m',H,t,ext,fun g gd keep p ip => ?_⟩
  exact (read Y S sy.2.1 D space g gd (σ.push p)
    (Fin.cases ip (fun u => keep _ (par u).1 (par u).2.1 _ (par u).2.2))).trans
    (UnarySchema.denote_iff φ σ p).symm

variable {D₀ : UnarySchema l} {G₀ : BinarySchema l}
    (read : Iq_read_d (N := U) D₀ G₀ σ (fun p x => M.PairMember I p.val x.val J))
    (old : M.IsFunctionSpace I E ω X) (bs : M.MemberSubset b s)
include read old bs

theoremₛ Sq_compile_d.exists_l (prog : Sfm_d I ω n F) (ra : M.PairMember I r a F)
    (op : Sop_d I 3 a i j) (ib : M.mem i b) (prev : Sq_compile_d I ω X R E Y S D J b s h n F j) :
    Sq_compile_d I ω X R E Y S D J b s h n F r := by
  have iw := hw.transitive (ZF.modelsKP Z) s sw i (bs i ib)
  intro m G base
  obtain_dep ⟨m₀,G₀,t₀,h₀,body⟩ := prev m G base
  obtain_dep ⟨m₁,G₁,t₁,h₁,dom⟩ := sq_unary_l I Z hw sy space sw par D₀ (bs i ib) h₀.program
  obtain_dep ⟨m₂,G₂,t₂,h₂,and'⟩ := sfm_and_l I Z hw h₁.program h₁.root (h₁.span _ h₀.root)
  obtain_dep ⟨m₃,G₃,t₃,h₃,ex⟩ := sfm_ex_l I Z hw h₂.program iw h₂.root
  obtain_dep ⟨T,ev⟩ := seval_exists_l I Z X R E F prog.2.1.1
  refine ⟨m₃,G₃,t₃,((h₀.comp I h₁).comp I h₂).comp I h₃,fun f fe g gd rel keep => ?_⟩
  have entry {p g'} (py : M.mem p Y) (ug : Senv_update_d I g i p g') :
      Ssat_d I Y S D G₂ m₂ t₂ g' ↔ (∃ x : U.Domain, M.PairMember I p x.val J) ∧
        Ssat_d I Y S D G₀ m₀ t₀ g' := by
    have gd' := (space g').mpr (ug.function_l I ((space g).mp gd) iw py)
    have dir := dom g' gd' (keep.update_l I ib ug) ⟨p,py⟩ ((ug.2 i p).mpr (.inl ⟨rfl,rfl⟩))
    exact (and' Y S D g' gd').trans (and_congr (dir.trans (read.domain _))
      (h₁.sat_l I Z h₀.program h₀.root Y S D g').symm)
  have lift {p g' x f'} (py : M.mem p Y) (xx : M.mem x X)
      (ug : Senv_update_d I g i p g') (uf : Senv_update_d I f i x f') (px : M.PairMember I p x J) :=
    body f' ((old f').mpr (uf.function_l I ((old f).mp fe) iw xx))
      g' ((space g').mpr (ug.function_l I ((space g).mp gd) iw py))
      (rel.update_l I px uf ug) (keep.update_l I ib ug)
  apply (ex Y S D g gd).trans
  apply Iff.trans _ (ssat_exists_l I Z prog ev ra op fe).symm
  constructor
  · rintro ⟨p,g',py,ug,sat⟩
    obtain ⟨⟨x,px⟩,yes⟩ := (entry py ug).mp sat
    obtain_dep ⟨f',uf,_⟩ := senv_update_exists_l I Z ((old f).mp fe) iw x.property
    exact ⟨x.val,f',x.property,uf,(lift py x.property ug uf px).mp yes⟩
  · rintro ⟨x,f',xx,uf,yes⟩
    obtain_dep ⟨p,px⟩ := read.onto ⟨x,xx⟩
    obtain_dep ⟨g',ug,_⟩ := senv_update_exists_l I Z ((space g).mp gd) iw p.property
    exact ⟨p.val,g',p.property,ug,(entry p.property ug).mpr
      ⟨⟨⟨x,xx⟩,px⟩,(lift p.property xx ug uf px).mpr yes⟩⟩

end YesMetaZFC.SetTheory.Internal
