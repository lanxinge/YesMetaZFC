import YesMetaZFC.Model.SetTheory.Internal.QuotientCompilation
import YesMetaZFC.Model.SetTheory.Internal.QuotientParameters

/-! # 将实际实参代入内部译文

输入值放在参数表以后。量化它的一个名字，核实名字关系后才执行译文。
没有要求同一输入拥有唯一名字。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
variable {ω X R E Y S D J b s h n F r f g m G t H c e i j x y p q a : M.Domain}

theoremₛ Sq_match_d.congr_l (p₀ : Sq_match_d I b J f g) (ag : Senv_agree_d I b g h) :
    Sq_match_d I b J f h :=
  fun i ib x p ix ip => p₀ i ib x p ix ((ag i p ib).mpr ip)

variable (Z : M.Models ZF) (hw : M.IsOmega ω)
    (sy : Smdl_d I e Y S) (space : M.IsFunctionSpace I D ω Y) (old : M.IsFunctionSpace I E ω X)
local_alias "V" => smdl_structure_l I (R := S) sy.2.1
include Z hw space old

theoremₛ Sq_compile_d.apply_l {v : Fin 2 → M.Domain} (π : Env V 2)
    (sw : M.mem s ω) (bs : M.MemberSubset b s) (ib : M.mem i b)
    (par : ∀ u, M.mem (v u) s ∧ ¬ M.mem (v u) b ∧ M.PairMember I (v u) (π.bound u).val h)
    (prog : Sfm_d I ω n F) (body : Sq_compile_d I ω X R E Y S D J b s h n F r)
    (fe : M.mem f E) (fh : Sq_match_d I b J f h) (φ : BinarySchema 2) :
    ∃ m G t, Sfm_d I ω m G ∧ M.mem t m ∧
      ∀ x, M.mem x X → ∀ xy : M.mem x Y, (∃ p, φ.denote π ⟨x,xy⟩ p) →
        (∀ p, φ.denote π ⟨x,xy⟩ p → M.PairMember I p.val x J) →
        ∀ f' g, Senv_update_d I f i x f' → M.mem g D → Senv_agree_d I s h g → M.PairMember I s x g →
          (Ssat_d I Y S D G m t g ↔ Ssat_d I X R E F n r f') := by
  have iw := hw.transitive (ZF.modelsKP Z) s sw i (bs i ib)
  obtain_dep ⟨a,sa,aw⟩ := hw.1.2 s sw
  obtain_dep ⟨m₀,G₀,t₀,h₀,correct⟩ := body n F prog
  let w : Fin 4 → M.Domain := Fin.cases i (Fin.cases s v)
  have slots : ∀ u, M.mem (w u) a := Fin.cases ((sa i).mpr (.inl (bs i ib)))
    (Fin.cases sa.predecessor_mem (fun u => (sa _).mpr (.inl (par u).1)))
  obtain_dep ⟨m₁,G₁,t₁,h₁,col⟩ := sfm_template_l I Z hw h₀.program φ.code.erase φ.code.closed w aw slots
  obtain_dep ⟨m₂,G₂,t₂,h₂,and'⟩ := sfm_and_l I Z hw h₁.program h₁.root (h₁.span _ h₀.root)
  obtain_dep ⟨m₃,G₃,t₃,h₃,ex⟩ := sfm_ex_l I Z hw h₂.program iw h₂.root
  refine ⟨m₃,G₃,t₃,h₃.program,h₃.root,?_⟩
  intro x xx xy exists' name f' g uf gd agree sx
  have rel := fh.congr_l I (h := g) fun j y jb => agree j y (bs j jb)
  have keep : Sq_keep_d I b s h g := fun j js _ p jp => (agree j p js).mp jp
  have f'e := (old f').mpr (uf.function_l I ((old f).mp fe) iw xx)
  have eq {p g'} (py : M.mem p Y) (ug : Senv_update_d I g i p g') :
      Ssat_d I Y S D G₂ m₂ t₂ g' ↔ φ.denote π ⟨x,xy⟩ ⟨p,py⟩ ∧ Ssat_d I X R E F n r f' := by
    have gd' := (space g').mpr (ug.function_l I ((space g).mp gd) iw py)
    have keep' := keep.update_l I ib ug
    have ne : s ≠ i := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) s (eq.symm ▸ bs i ib)
    have ip := (ug.2 i p).mpr (.inl ⟨rfl,rfl⟩)
    have sx' := (ug.2 s x).mpr (.inr ⟨ne,sx⟩)
    have test := col Y S sy.2.1 D space g' gd' ((π.push ⟨x,xy⟩).push ⟨p,py⟩)
      (Fin.cases ip (Fin.cases sx' (fun u => keep' _ (par u).1 (par u).2.1 _ (par u).2.2)))
    apply (and' Y S D g' gd').trans
    rw [test,← h₁.sat_l I Z h₀.program h₀.root Y S D g']
    apply Iff.trans (and_congr (BinarySchema.denote_iff φ π ⟨x,xy⟩ ⟨p,py⟩).symm Iff.rfl)
    exact and_congr_right fun ok => correct f' f'e g' gd' (rel.update_l I (name _ ok) uf ug) keep'
  apply (ex Y S D g gd).trans
  constructor
  · rintro ⟨p,g',py,ug,holds⟩
    exact ((eq py ug).mp holds).2
  · intro holds
    obtain_dep ⟨p,ok⟩ := exists'
    obtain_dep ⟨g',ug,_⟩ := senv_update_exists_l I Z ((space g).mp gd) iw p.property
    exact ⟨p.val,g',p.property,ug,(eq p.property ug).mpr ⟨ok,holds⟩⟩

end YesMetaZFC.SetTheory.Internal
