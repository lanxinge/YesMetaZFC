import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalEnumeration
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSeparation

/-! # 相对 Jensen 层内的有界单射运算 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

private theorem ja_injection_build_l (Z : M.Models ZF) {A α C D E : M.Domain} (oa : M.IsOrdinal α)
    (hC : Ja_value_d A α C) (dC : M.mem D C) (eC : M.mem E C) {n} (φ : Delta0UnarySchema n) (η : Env M n)
    (pars : ∀ i, M.mem (η.bound i) C) {P : M.Domain → M.Domain → Prop}
    (read : ∀ q, φ.toUnarySchema.denote η q ↔ ∃ x, M.mem x D ∧ ∃ y, M.mem y E ∧ KPair_d M q x y ∧ P x y)
    (total : ∀ x, M.mem x D → ∃ y, M.mem y E ∧ P x y)
    (unique : ∀ {x y z}, P x y → P x z → y = z) (inject : ∀ {x y z}, P x z → P y z → x = y) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ F, M.mem F C ∧ M.IsSetInjectionFromTo I F D E ∧
      ∀ x y, Rd_entry_d x y F ↔ M.mem x D ∧ M.mem y E ∧ P x y := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨X,xC,hX⟩ := ja_prod_l k (ja_value_closed_l (ZF.models_kpi_l Z) oa hC).1 dC eC
  obtain_dep ⟨F,fC,hF⟩ := ja_separation_l Z oa hC xC φ η pars
  have entry x y : Rd_entry_d x y F ↔ M.mem x D ∧ M.mem y E ∧ P x y := by
    constructor
    · rintro ⟨q,kq,qF⟩
      obtain_dep ⟨a,aD,b,bE,kp,p⟩ := (read q).mp ((hF q).mp qF).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M kp kq
      exact ⟨aD,bE,p⟩
    · rintro ⟨xD,yE,p⟩
      obtain_dep ⟨q,kq⟩ := I.total x y
      exact ⟨q,kq,(hF q).mpr ⟨(hX q).mpr ⟨x,xD,y,yE,kq⟩,(read q).mpr ⟨x,xD,y,yE,kq,p⟩⟩⟩
  have rel : M.IsSetRelation I F := fun q hq =>
    ((hX q).mp ((hF q).mp hq).1).elim fun x ⟨_,y,_,kq⟩ => ⟨x,y,kq⟩
  have row x (hx : M.mem x D) : ∃ y, M.mem y E ∧ Rd_entry_d x y F :=
    (total x hx).imp fun y ⟨hy,h⟩ => ⟨hy,(entry x y).mpr ⟨hx,hy,h⟩⟩
  exact ⟨F,fC,⟨⟨⟨rel,fun x y z xy xz => unique ((entry x y).mp xy).2.2 ((entry x z).mp xz).2.2⟩,
    fun x => ⟨fun hx => (row x hx).imp (fun y h => h.2),fun ⟨y,h⟩ => ((entry x y).mp h).1⟩,row⟩,
    fun x y z xz yz => inject ((entry x z).mp xz).2.2 ((entry y z).mp yz).2.2⟩,entry⟩

/-- 层内双射的逆图仍在同一层。 -/
theorem ja_inverse_bij_l (Z : M.Models ZF) {A α C D E F : M.Domain} (oa : M.IsOrdinal α)
    (hC : Ja_value_d A α C) (dC : M.mem D C) (eC : M.mem E C) (fC : M.mem F C)
    (f : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) F D E) :
    ∃ G, M.mem G C ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) G E D ∧
      ∀ x y, Rd_entry_d x y G ↔ Rd_entry_d y x F := by
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ (Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest) (rd_entry0_m .newest (.bound 1) (.bound 5)))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))) }
  let η : Env M 3 := ⟨fun i => [E,D,F].get i,fun _ => F⟩
  have read q : φ.toUnarySchema.denote η q ↔ ∃ x, M.mem x E ∧ ∃ y, M.mem y D ∧ KPair_d M q x y ∧ Rd_entry_d y x F := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,kpair0_sat_l Z.1,rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨G,gC,g,entry⟩ := ja_injection_build_l Z oa hC eC dC φ η
    (Fin.cases eC (Fin.cases dC (Fin.cases fC (fun j => j.elim0)))) read f.2 (fun h j => f.1.2 _ _ _ h j)
    (fun h j => f.1.1.1.2 _ _ _ h j)
  have back x y := (entry x y).trans ⟨And.right ∘ And.right,fun h =>
    ⟨f.1.1.output_mem_of_pairMember h,f.1.1.input_mem_of_pairMember h,h⟩⟩
  exact ⟨G,gC,⟨g,fun y hy => (f.1.1.2.2 y hy).imp (fun x ⟨hx,hyx⟩ => ⟨hx,(back x y).mpr hyx⟩)⟩,back⟩

/-- 在共同的层内复合实际单射。 -/
theorem ja_comp_inj_l (Z : M.Models ZF) {A α C D E U F G : M.Domain} (oa : M.IsOrdinal α)
    (hC : Ja_value_d A α C) (dC : M.mem D C) (eC : M.mem E C) (uC : M.mem U C) (fC : M.mem F C) (gC : M.mem G C)
    (f : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) F D E)
    (g : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) G E U) :
    ∃ H, M.mem H C ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) H D U := by
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ (Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3) (Formula.existsMem (.bound 5)
      (.conj (kpair0_m (.bound 3) (.bound 2) (.bound 1))
        (.conj (rd_entry0_m (.bound 2) .newest (.bound 7)) (rd_entry0_m .newest (.bound 1) (.bound 8)))))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))) }
  let η : Env M 5 := ⟨fun i => [D,U,E,F,G].get i,fun _ => G⟩
  have read q : φ.toUnarySchema.denote η q ↔ ∃ x, M.mem x D ∧ ∃ y, M.mem y U ∧ KPair_d M q x y ∧
      ∃ z, M.mem z E ∧ Rd_entry_d x z F ∧ Rd_entry_d z y G := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,kpair0_sat_l Z.1,rd_entry0_sat_l Z.1]
    refine exists_congr fun x => and_congr_right fun _ => exists_congr fun y => and_congr_right fun _ => ?_
    exact ⟨fun ⟨z,ze,kq,xz,zy⟩ => ⟨kq,z,ze,xz,zy⟩,fun ⟨kq,z,ze,xz,zy⟩ => ⟨z,ze,kq,xz,zy⟩⟩
  obtain_dep ⟨H,hC',h,_⟩ := ja_injection_build_l Z oa hC dC uC φ η
    (Fin.cases dC (Fin.cases uC (Fin.cases eC (Fin.cases fC (Fin.cases gC (fun j => j.elim0)))))) read
    (fun x hx => (f.1.2.2 x hx).elim fun z ⟨ze,xz⟩ =>
      (g.1.2.2 z ze).imp fun y ⟨yu,zy⟩ => ⟨yu,z,ze,xz,zy⟩)
    (fun ⟨z,_,xz,zy⟩ ⟨t,_,xt,ty⟩ => g.1.1.2 _ _ _ (f.1.1.2 _ _ _ xz xt ▸ zy) ty)
    (fun ⟨z,_,xz,zy⟩ ⟨t,_,xt,ty⟩ => f.2 _ _ _ (g.2 _ _ _ zy ty ▸ xz) xt)
  exact ⟨H,hC',h⟩

variable (k : M.Models KP) in
private set_predicate Ra_si_prod_d / ra_si_prod_m (D E F p q) in M using k.1 :=
  ⟪∃ a ∈ D, ∃ b ∈ D, ∃ x ∈ E, ∃ y ∈ E, kpair0_sat_l(p,a,b) ∧ kpair0_sat_l(q,x,y) ∧
    rd_entry0_sat_l(a,x,F) ∧ rd_entry0_sat_l(b,y,F)⟫

private theorem ra_si_prod_delta_l {d} (D E F p q : Term d) : (ra_si_prod_m D E F p q).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))

/-- 把层内单射逐坐标作用于序数方块，整个乘积图仍在层内。 -/
theorem ja_square_map_l (Z : M.Models ZF) {A α C D E X Y F : M.Domain} (oa : M.IsOrdinal α)
    (hC : Ja_value_d A α C) (dC : M.mem D C) (eC : M.mem E C) (xC : M.mem X C) (yC : M.mem Y C) (fC : M.mem F C)
    (f : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) F D E)
    (hX : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) X D D)
    (hY : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) Y E E) :
    ∃ G, M.mem G C ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) G X Y := by
  let k := ZF.modelsKP Z
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ (Formula.existsMem (.bound 1) (Formula.existsMem (.bound 3)
      (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
        (ra_si_prod_m (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (ra_si_prod_delta_l ..))) }
  let η : Env M 5 := ⟨fun i => [X,Y,D,E,F].get i,fun _ => F⟩
  have read q : φ.toUnarySchema.denote η q ↔ ∃ p, M.mem p X ∧ ∃ w, M.mem w Y ∧ KPair_d M q p w ∧ Ra_si_prod_d D E F p w := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,kpair0_sat_l Z.1,ra_si_prod_sat_l k]
    rfl
  obtain_dep ⟨G,gC,g,_⟩ := ja_injection_build_l Z oa hC xC yC φ η
    (Fin.cases xC (Fin.cases yC (Fin.cases dC (Fin.cases eC (Fin.cases fC (fun j => j.elim0)))))) read
    (fun p hp => by
      obtain_dep ⟨a,ad,b,bd,kp⟩ := (hX p).mp hp
      obtain_dep ⟨x,xe,ax⟩ := f.1.2.2 a ad
      obtain_dep ⟨y,ye,by'⟩ := f.1.2.2 b bd
      obtain_dep ⟨q,kq⟩ := (kp_pair_l k).total x y
      exact ⟨q,(hY q).mpr ⟨x,xe,y,ye,kq⟩,a,ad,b,bd,x,xe,y,ye,kp,kq,ax,by'⟩)
    (fun ⟨a,_,b,_,x,_,y,_,kp,kq,ax,by'⟩ ⟨a',_,b',_,x',_,y',_,kp',kq',ax',by''⟩ => by
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M kp kp'
      obtain rfl := f.1.1.2 _ _ _ ax ax'
      obtain rfl := f.1.1.2 _ _ _ by' by''
      exact kpair_unique_l M Z.1 kq kq')
    (fun ⟨a,_,b,_,x,_,y,_,kp,kq,ax,by'⟩ ⟨a',_,b',_,x',_,y',_,kp',kq',ax',by''⟩ => by
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M kq kq'
      obtain rfl := f.2 _ _ _ ax ax'
      obtain rfl := f.2 _ _ _ by' by''
      exact kpair_unique_l M Z.1 kp kp')
  exact ⟨G,gC,g⟩

end YesMetaZFC.SetTheory.InnerModel
