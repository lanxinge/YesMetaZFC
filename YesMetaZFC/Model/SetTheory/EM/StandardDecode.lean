import YesMetaZFC.Model.SetTheory.EM.StandardSkolem

/-! # 标准根行的内部公式反编译 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 沿标准根行下方的实际指令反编译。程序长度和变量编号均可非标准；
    存在量词只更新其指定的坐标。 -/
theorem ssat_standard_l (z : M.Models ZF) {ω F n r : M.Domain} (hF : Sfm_d I ω n F)
    {k d : Nat} (hr : M.mem r n) (nr : Num_d k r) (v : M.Domain → Term d)
    (closed : ∀ i, (v i).freeSupport = []) :
    ∃ φ : Formula 0 d, φ.FreeClosed ∧
      ∀ {c X R E H : M.Domain} (source : Smdl_d I c X R)
        (_ext : Extensional (smdl_structure_l I (R := R) source.2.1)),
        M.IsFunctionSpace I E ω X → Seval_d I X R E F n H →
        ∀ (ρ : Env (smdl_structure_l I (R := R) source.2.1) d) f,
        M.mem f E → (∀ i, M.mem i ω → M.PairMember I i ((v i).eval ρ).val f) →
        (Ssat_d I X R E F n r f ↔ Definitional.Semantics.satisfies Semantics.interpretation ρ φ) := by
  classical
  induction k using Nat.strongRecOn generalizing r d with
  | ind k ih =>
    obtain_dep ⟨a, ra⟩ := (hF.2.1.2.2 r).mp hr
    rcases hF.2.2 r a ra with ⟨i,j,op,hi,hj⟩ | ⟨i,j,op,hi,hj⟩ | ⟨i,j,op,hi,hj⟩ | ⟨i,j,op,hi,hj⟩
    · exact ⟨.mem (v i) (v j), ⟨closed i,closed j⟩, fun _ _ hE hH ρ f hf read =>
        ssat_rel_l I z hF hH ra op hE hf (read i hi) (read j hj)⟩
    · refine ⟨st_eq_m (v i) (v j), st_eq_closed_l _ _ (closed i) (closed j), fun _ ext hE hH ρ f hf read => ?_⟩
      rw [st_eq_sat_l ext]
      exact (ssat_eq_l I z hF hH ra op hE hf (read i hi) (read j hj)).trans
        ⟨Subtype.ext, congrArg Subtype.val⟩
    · obtain_dep ⟨p,np⟩ := (wt_num_members_l z.1 nr i).mp hi
      obtain_dep ⟨q,nq⟩ := (wt_num_members_l z.1 nr j).mp hj
      obtain_dep ⟨φ,fc,rf⟩ := ih p.val p.isLt (hF.2.1.1.transitive r hr i hi) np v closed
      obtain_dep ⟨ψ,pc,rp⟩ := ih q.val q.isLt (hF.2.1.1.transitive r hr j hj) nq v closed
      exact ⟨.neg (.disj φ ψ), ⟨fc,pc⟩, fun src ext hE hH ρ f hf read => (ssat_nor_l I z hF hH ra op hf).trans
        (not_congr (or_congr (rf src ext hE hH ρ f hf read) (rp src ext hE hH ρ f hf read)))⟩
    · let w (l : M.Domain) : Term (d+1) := if l = i then .newest else (v l).weaken
      have wc l : (w l).freeSupport = [] := by by_cases e : l = i <;> simp [w,e,closed]
      obtain_dep ⟨p,np⟩ := (wt_num_members_l z.1 nr j).mp hj
      obtain_dep ⟨φ,fc,rp⟩ := ih p.val p.isLt (hF.2.1.1.transitive r hr j hj) np w wc
      refine ⟨.existsE φ,fc,?_⟩
      intro c X R E H source ext hE hH ρ f hf read
      refine (ssat_exists_l I z hF hH ra op hf).trans ?_
      change (∃ x g, M.mem x X ∧ Senv_update_d I f i x g ∧ Ssat_d I X R E F n j g) ↔ ∃ y, _
      have eval (y : (smdl_structure_l I (R := R) source.2.1).Domain) g
          (hg : Senv_update_d I f i y.val g) l (hl : M.mem l ω) :
          M.PairMember I l ((w l).eval (ρ.push y)).val g := by
        by_cases e : l = i
        · exact (hg.2 l _).mpr (Or.inl ⟨e,by simp [w,e,Definitional.Term.eval_newest]⟩)
        · exact (hg.2 l _).mpr (Or.inr ⟨e,by simpa [w,e] using read l hl⟩)
      constructor
      · rintro ⟨x,g,hx,hg,hs⟩
        exact ⟨⟨x,hx⟩,(rp source ext hE hH (ρ.push ⟨x,hx⟩) g ((hE g).mpr (hg.function_l I ((hE f).mp hf) hi hx))
          (eval ⟨x,hx⟩ g hg)).mp hs⟩
      · rintro ⟨y,hy⟩
        obtain_dep ⟨g,hg,fg⟩ := senv_update_exists_l I z ((hE f).mp hf) hi y.property
        exact ⟨y.val,g,y.property,hg,(rp source ext hE hH (ρ.push y) g ((hE g).mpr fg) (eval y g hg)).mpr hy⟩

end YesMetaZFC.SetTheory.Internal
