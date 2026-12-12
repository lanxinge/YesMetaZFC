import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCopyEmbedding
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLimitStage
import YesMetaZFC.Model.SetTheory.DirectedSystem.Isomorphism

/-! # 单测度迭代的极限商复制

同一阶段的复制图作用于带标号代表的第二坐标。交换方块把这个作用传到规范商，
其中非对角边给出真实隶属的保持性与良基性回拉。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

structure Dj_lim_copy_d (k : M.Models KP) (α Q₀ G₀ K₀ Q G K J : M.Domain) : Prop where
  function : M.IsSetFunction (kp_pair_l k) J
  domain : M.IsDomainOf (kp_pair_l k) α J
  stages : ∀ i f c X A R d Y B S, Rd_entry_d i f J → Rd_entry_d i c Q₀ → Rd_entry_d i d Q →
    ∀ (s : Spred_d (kp_pair_l k) c X A R) (t : Spred_d (kp_pair_l k) d Y B S),
      Spred_s0map_d (kp_pair_l k) c R d S f s.1 t.1
  square : ∀ i j f g p q, Rd_entry_d i f J → Rd_entry_d j g J → It_map_d G₀ i j p →
    It_map_d G i j q → Dj_copy_square_d f p q g
  critical : ∀ i f a b, Rd_entry_d i f J → Rd_entry_d i a K₀ → Rd_entry_d i b K → Rd_entry_d a b f

private set_predicate Dj_tag_copy_d / dj_tag_copy_m (J u v) in M :=
  ⟪∃ i a b f, kpair_sat_l(u,i,a) ∧ kpair_sat_l(v,i,b) ∧ rd_entry_sat_l(i,f,J) ∧ rd_entry_sat_l(a,b,f)⟫

set_predicate Dj_class_copy_d / dj_class_copy_m (q₀ J q B D) in M :=
  ⟪∃ i a b f u v, rd_entry_sat_l(i,f,J) ∧ rd_entry_sat_l(a,b,f) ∧ kpair_sat_l(u,i,a) ∧
    kpair_sat_l(v,i,b) ∧ rd_entry_sat_l(u,B,q₀) ∧ rd_entry_sat_l(v,D,q)⟫

private theorem dj_copy_tags_l (Z : M.Models ZF)
    {α L Q₀ G₀ K₀ Q G K J A₀ p₀ H₀ R₀ A p H R : M.Domain}
    (s : Dj_lim_diagram_d (kp_pair_l (ZF.modelsKP Z)) α L Q₀ G₀ K₀)
    (t : Dj_lim_diagram_d (kp_pair_l (ZF.modelsKP Z)) α L Q G K)
    (h : Dj_lim_copy_d (ZF.modelsKP Z) α Q₀ G₀ K₀ Q G K J)
    (s₀ : It_system_d α L Q₀ G₀ A₀ p₀ H₀ R₀) (s₁ : It_system_d α L Q G A p H R) :
    ∃ F, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) F A₀ A ∧
      (∀ u v, Rd_entry_d u v F ↔ M.mem u A₀ ∧ Dj_tag_copy_d J u v) ∧
      (∀ u v i, Rd_entry_d u i p₀ → Rd_entry_d u v F → Rd_entry_d v i p) ∧
      (∀ x y u v, Rd_entry_d x y H₀ → Rd_entry_d x u F → Rd_entry_d y v F → Rd_entry_d u v H) ∧
      ∀ x y i u v, Rd_entry_d x i p₀ → Rd_entry_d y i p₀ → Rd_entry_d x u F → Rd_entry_d y v F →
        (Rd_entry_d x y R₀ ↔ Rd_entry_d u v R) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨C₀,hQ₀⟩ := it_model_family_l k s.relation.model_function s.relation.model_domain
  obtain_dep ⟨C,hQ⟩ := it_model_family_l k t.relation.model_function t.relation.model_domain
  have stage {i f} (hf : Rd_entry_d i f J) : ∃ c X R d Y S, Rd_entry_d i c Q₀ ∧ Rd_entry_d i d Q ∧
      Smdl_d I c X R ∧ Smdl_d I d Y S ∧ M.IsSetInjectionFromTo I f X Y ∧
      ∀ a b u v, Rd_entry_d a u f → Rd_entry_d b v f → (Rd_entry_d a b R ↔ Rd_entry_d u v S) := by
    have hi := (h.domain i).mpr ⟨f,hf⟩
    obtain_dep ⟨c,_,ic⟩ := hQ₀.2.1 i hi
    obtain_dep ⟨d,_,id'⟩ := hQ.2.1 i hi
    obtain_dep ⟨X,R,mX⟩ := s.relation.models i c ic
    obtain_dep ⟨Y,S,mY⟩ := t.relation.models i d id'
    obtain_dep ⟨_,_,_,_,_,_,sx⟩ := s.source i c X R ic mX
    obtain_dep ⟨_,_,_,_,_,_,sy⟩ := t.source i d Y S id' mY
    have f₀ := h.stages i f c X _ R d Y _ S hf ic id' sx sy
    exact ⟨c,X,R,d,Y,S,ic,id',mX,mY,f₀.inject,fun _ _ _ _ a b => spred_s0_atoms_l I k sx sy f₀ a b⟩
  have bound {i f a b v} (vf : KPair_d M v i b) (hf : Rd_entry_d i f J) (ab : Rd_entry_d a b f) : M.mem v A := by
    obtain_dep ⟨_,_,_,d,Y,S,_,id',_,mY,inj,_⟩ := stage hf
    exact (s₁.tags.nodes v).mpr ⟨i,b,(h.domain i).mpr ⟨f,hf⟩,vf,d,Y,S,id',mY.1,
      inj.1.output_mem_of_pairMember ab⟩
  let ψ : BinarySchema 1 := {code := closedₛ dj_tag_copy_m (.bound 2) (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => J, fun _ => J⟩
  have sat u v : ψ.denote ρ u v ↔ Dj_tag_copy_d J u v := by
    simp only [ψ,schema_read,dj_tag_copy_sat_l k.1]; rfl
  obtain_dep ⟨F,hF,edges⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ ρ (source := A₀) (target := A)
    (fun u hu => by
      obtain_dep ⟨i,a,hi,ua,at'⟩ := (s₀.tags.nodes u).mp hu
      obtain_dep ⟨f,hf⟩ := (h.domain i).mp hi
      obtain_dep ⟨c,_,_,_,_,_,ic,_,mX,_,inj,_⟩ := stage hf
      obtain_dep ⟨b,_,ab⟩ := inj.1.2.2 a ((ep_at_read_l hQ₀ ic mX.1).mp at')
      obtain ⟨v,vb⟩ := I.total i b
      exact ⟨v,(sat u v).mpr ⟨i,a,b,f,ua,vb,hf,ab⟩⟩)
    (fun u _ v w hv hw => by
      obtain_dep ⟨i,a,b,f,ua,vb,if',ab⟩ := (sat u v).mp hv
      obtain_dep ⟨j,x,y,g,ux,wy,jg,xy⟩ := (sat u w).mp hw
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ua ux
      obtain rfl := h.function.2 i f g if' jg
      obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,inj,_⟩ := stage if'
      exact I.unique (inj.1.1.2 a b y ab xy ▸ vb) wy)
    (fun u v _ hv => by
      obtain_dep ⟨_,_,_,_,_,vb,hf,ab⟩ := (sat u v).mp hv
      exact bound vb hf ab)
  have read u v := (edges u v).trans (and_congr_right fun _ => sat u v)
  have label {u v i} (ui : Rd_entry_d u i p₀) (uv : Rd_entry_d u v F) :
      ∃ a b f, KPair_d M u i a ∧ KPair_d M v i b ∧ Rd_entry_d i f J ∧ Rd_entry_d a b f := by
    obtain_dep ⟨hu,j,a,b,f,ua,vb,jf,ab⟩ := (read u v).mp uv
    have uj := (s₀.tags.index u j a ua).mpr hu
    obtain rfl := (fn0_function_l k s₀.tags.projection).1.2 u i j ui uj
    exact ⟨a,b,f,ua,vb,jf,ab⟩
  refine ⟨F,⟨hF,?_⟩,read,?_,?_,?_⟩
  · intro u v w uw vw
    obtain_dep ⟨_,i,a,b,f,ua,wb,if',ab⟩ := (read u w).mp uw
    obtain_dep ⟨_,j,x,y,g,vx,wy,jg,xy⟩ := (read v w).mp vw
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M wb wy
    obtain rfl := h.function.2 i f g if' jg
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,inj,_⟩ := stage if'
    exact I.unique (inj.2 a x b ab xy ▸ ua) vx
  · intro u v i ui uv
    obtain_dep ⟨_,b,_,_,vb,_,_⟩ := label ui uv
    exact (s₁.tags.index v i b vb).mpr (hF.output_mem_of_pairMember uv)
  · intro x y u v xy xu yv
    obtain_dep ⟨i,_,xi⟩ := s₀.tags.projection.2.1 x (s₀.system.bound x y xy).1
    obtain_dep ⟨j,_,yj⟩ := s₀.tags.projection.2.1 y (s₀.system.bound x y xy).2
    obtain_dep ⟨a,b,f,xa,ub,if',ab⟩ := label xi xu
    obtain_dep ⟨a',b',g,ya,vb,jg,ab'⟩ := label yj yv
    obtain_dep ⟨_,_,p,ijp,aa⟩ := (s₀.arrows x y i j a a' xa ya).mp xy
    have ui := (s₁.tags.index u i b ub).mpr (hF.output_mem_of_pairMember xu)
    obtain_dep ⟨w,wj,uw⟩ := s₁.system.total u i j ui (s₀.system.forward x y i j xi yj xy)
    obtain_dep ⟨b'',wb,_⟩ := s₁.tags.label_l wj
    obtain_dep ⟨_,_,q,ijq,bb⟩ := (s₁.arrows u w i j b b'' ub wb).mp uw
    have ag := h.square i j f g p q if' jg ijp ijq a b a' b'' ab aa bb
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,inj,_⟩ := stage jg
    exact I.unique (inj.1.1.2 a' b'' b' ag ab' ▸ wb) vb ▸ uw
  · intro x y i u v xi yi xu yv
    obtain_dep ⟨a,b,f,xa,ub,if',ab⟩ := label xi xu
    obtain_dep ⟨a',b',g,ya,vb,ig,ab'⟩ := label yi yv
    obtain rfl := h.function.2 i f g if' ig
    obtain_dep ⟨c,X,R,d,Y,S,ic,id',mX,mY,_,atom⟩ := stage if'
    have ui := (s₁.tags.index u i b ub).mpr (hF.output_mem_of_pairMember xu)
    have vi := (s₁.tags.index v i b' vb).mpr (hF.output_mem_of_pairMember yv)
    exact (dj_tag_rel_l s₀.tags hQ₀ ic mX.1 xa ya xi yi).trans
      ((atom a a' b b' ab ab').trans (dj_tag_rel_l s₁.tags hQ id' mY.1 ub vb ui vi).symm)

/-- 迭代复制在两边的规范商上给出实图，故可以回拉目标商的良基性。 -/
theorem Dj_limit_raw_d.copy_l (Z : M.Models ZF)
    {α L Q₀ G₀ K₀ Q G K J A₀ p₀ H₀ R₀ q₀ c₀ C₀ S₀ E₀ A p H R q c C S E : M.Domain}
    (s : Dj_lim_diagram_d (kp_pair_l (ZF.modelsKP Z)) α L Q₀ G₀ K₀)
    (t : Dj_lim_diagram_d (kp_pair_l (ZF.modelsKP Z)) α L Q G K)
    (copy : Dj_lim_copy_d (ZF.modelsKP Z) α Q₀ G₀ K₀ Q G K J)
    (raw₀ : Dj_limit_raw_d α L Q₀ G₀ A₀ p₀ H₀ R₀ q₀ c₀ C₀ S₀ E₀)
    (raw : Dj_limit_raw_d α L Q G A p H R q c C S E) :
    ∃ F, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) F C₀ C ∧
      (∀ B D, Rd_entry_d B D F ↔ Dj_class_copy_d q₀ J q B D) ∧
      ∀ B D U V, Rd_entry_d B U F → Rd_entry_d D V F → (Rd_entry_d B D E₀ ↔ Rd_entry_d U V E) := by
  let l₀ := raw₀.2.1
  let l := raw.2.1
  obtain_dep ⟨f,f_inj,read,idx,move,atom⟩ := dj_copy_tags_l Z s t copy raw₀.1 raw.1
  obtain_dep ⟨F,F_inj,proj,rel⟩ := di_copy_l Z raw₀.1.system raw.1.system l₀ l f_inj idx move atom
  refine ⟨F,F_inj,fun B D => ⟨?_,?_⟩,?_⟩
  · intro BD
    obtain_dep ⟨u,ub⟩ := (l₀.range B).mp (F_inj.1.input_mem_of_pairMember BD)
    obtain_dep ⟨v,hv,uv⟩ := f_inj.1.2.2 u (l₀.projection.bound_l ub).1
    obtain_dep ⟨D',_,vD⟩ := l.projection.2.1 v hv
    obtain_dep ⟨_,i,a,b,f,ua,vb,if',ab⟩ := (read u v).mp uv
    have eq := F_inj.1.1.2 B D' D (proj u v B D' ub uv vD) BD
    exact ⟨i,a,b,f,u,v,if',ab,ua,vb,ub,eq ▸ vD⟩
  · rintro ⟨i,a,b,g,u,v,ig,ab,ua,vb,ub,vd⟩
    exact proj u v B D ub ((read u v).mpr ⟨(l₀.projection.bound_l ub).1,i,a,b,g,ua,vb,ig,ab⟩) vd
  · intro B D U V bu dv
    have eq : B = D ↔ U = V := ⟨fun e => F_inj.1.1.2 D U V (e ▸ bu) dv,
      fun e => F_inj.2 B D V (e ▸ bu) dv⟩
    have read_mem {C S E X Y} (m : Di_mem_d C S E) (hx : M.mem X C) (hy : M.mem Y C) :
        Rd_entry_d X Y E ↔ Rd_entry_d X Y S ∧ X ≠ Y :=
      (m.2 X Y).trans ((and_iff_right hx).trans (and_iff_right hy))
    exact (read_mem raw₀.2.2.2.2.1 (F_inj.1.input_mem_of_pairMember bu) (F_inj.1.input_mem_of_pairMember dv)).trans
      ((and_congr (rel B D U V bu dv) (not_congr eq)).trans
        (read_mem raw.2.2.2.2.1 (F_inj.1.output_mem_of_pairMember bu) (F_inj.1.output_mem_of_pairMember dv)).symm)

end YesMetaZFC.SetTheory.InnerModel
