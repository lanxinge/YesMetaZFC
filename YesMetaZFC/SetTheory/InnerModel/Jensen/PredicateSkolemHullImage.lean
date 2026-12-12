import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedFinite
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Rank

/-! # 最小规范壳的像

内部有限实参列经限制图的逆与复合恢复。像和原像均保持规范 Skolem 闭性，
于是最小壳和它的种子一起沿初等图搬运。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private theorem skolem_fixed_l (Z : M.Models ZF)
    {ω c X A R d Y B S j α β : M.Domain} (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (hx : Ja_value_d A α X) (hy : Ja_value_d B β Y)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j sx.1 sy.1) :
    let I := kp_pair_l (ZF.modelsKP Z)
    (∀ n, M.mem n ω → Rd_entry_d n n j) ∧ ∀ a n F r, Ss1_formula_d I ω a n F r → Rd_entry_d a a j := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨u,uX⟩ := sx.1.2.1
  obtain_dep ⟨ω',hw',nat⟩ := KPi.exists_omega_l K
  have nt n (hn : M.mem n ω) := ja_natural_mem_l Z hx uX ((nat n).mp (hw.eq_l Z.1 hw' ▸ hn))
  have tx := ja_value_trans_l K hx
  have ty := ja_value_trans_l K hy
  obtain_dep ⟨V,rank⟩ := ZF.v_exists_l I Z (hw.isOrdinal k)
  have hf := f.hf_fixed_l Z hw rank sx sy tx ty (ja_value_closed_l K oa hx).1 nt
  exact ⟨f.nat_fixed_l Z hw sx sy tx ty nt,fun a n F r ha => hf a (rd_sformula_mem_l Z hw
    (rd_v_limit_closed_l Z (hw.isLimitOrdinal k) rank) (fun i hi => ZF.v_ordinal_mem_l I Z rank hi) ha.1)⟩

/-- 规范闭壳的实际像仍对目标层的规范选值封闭。 -/
theorem Ra_sw_closed_d.image_l (Z : M.Models ZF)
    {ω α β γ δ A X L c R B Y P d S j H H' : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hx : Ja_value_d A α X) (ob : M.IsOrdinal β) (hy : Ja_value_d B β Y)
    (og : M.IsOrdinal γ) (hl : Ra_order_value_d A γ X L) (od : M.IsOrdinal δ) (hp : Ra_order_value_d B δ Y P)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S)
    (f : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j sx.1 sy.1)
    (h : Ra_sw_closed_d (ZF.modelsKP Z) ω A X L H)
    (im : ∀ y, M.mem y H' ↔ ∃ x, M.mem x H ∧ Rd_entry_d x y j) :
    Ra_sw_closed_d (ZF.modelsKP Z) ω B Y P H' := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have g := f.s0_l I
  have tx := ja_value_trans_l K hx
  have ty := ja_value_trans_l K hy
  have cl := (ja_value_closed_l K oa hx).1
  obtain ⟨nat,code⟩ := skolem_fixed_l Z hw oa hx hy sx sy g
  obtain_dep ⟨J,r⟩ := ZF.exists_restriction Z I j H
  have inc y (hy : M.mem y H') : M.mem y Y :=
    ((im y).mp hy).elim fun _ hy => f.inject.1.output_mem_of_pairMember hy.2
  have jf := r.isSetFunctionFromTo f.inject.1 h.1
  have bij : M.IsSetBijectionFromTo I J H H' := by
    refine ⟨⟨⟨jf.1,jf.2.1,?_⟩,fun x y z xz yz => f.inject.2 x y z ((r.2 x z).mp xz).2 ((r.2 y z).mp yz).2⟩,?_⟩
    · intro x hx
      obtain_dep ⟨y,_,xy⟩ := jf.2.2 x hx
      exact ⟨y,(im y).mpr ⟨x,hx,((r.2 x y).mp xy).2⟩,xy⟩
    · intro y hy
      exact ((im y).mp hy).imp fun x hx => ⟨hx.1,(r.2 x y).mpr hx⟩
  obtain_dep ⟨E,inv,er⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
  refine ⟨inc,?_⟩
  intro u hu a n F l ha i hi b hb s fs y yY val
  obtain_dep ⟨v,vH,vu⟩ := (im u).mp hu
  obtain_dep ⟨s₀,fn,read⟩ := ZF.exists_compositionFunction Z I fs inv.1.1
  have fnX := fn.mono_target_l I h.1
  have sX := rd_finite_seq_mem_l Z hw cl (h.1 v vH) hb fnX
  obtain_dep ⟨t,_,st⟩ := f.inject.1.2.2 s₀ sX
  have ft := g.function_image_l k sx sy tx ty cl (nat b hb) st fnX
  have eq := (fn0_of_function_l k ft).ext_l k.1 (fn0_of_function_l k fs) fun l hl => by
    obtain_dep ⟨z,zH,lz⟩ := fs.2.2 l hl
    obtain_dep ⟨x,_,zx⟩ := inv.1.1.2.2 z zH
    have xz := ((r.2 x z).mp ((er z x).mp zx)).2
    have lx := (read l x).mpr ⟨hl,z,lz,zx⟩
    exact ⟨z,(g.entry_l k sx sy tx ty (nat l ((hw.isOrdinal k).transitive b hb l hl)) xz st).mp lx,lz⟩
  obtain_dep ⟨x,xy,src⟩ := (f.sw_graph_l Z oa hx ob hy og hl od hp sx sy vu (code a n F l ha)
    (nat i hi) (eq ▸ st)).2 y yY val
  exact (im y).mpr ⟨x,h.2 v vH a n F l ha i hi b hb s₀ fn x (f.inject.1.input_mem_of_pairMember xy) src,xy⟩

/-- 目标的闭壳也可以沿同一图取实际原像。 -/
theorem Ra_sw_closed_d.preimage_l (Z : M.Models ZF)
    {ω α β γ δ A X L c R B Y P d S j H H' : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hx : Ja_value_d A α X) (ob : M.IsOrdinal β) (hy : Ja_value_d B β Y)
    (og : M.IsOrdinal γ) (hl : Ra_order_value_d A γ X L) (od : M.IsOrdinal δ) (hp : Ra_order_value_d B δ Y P)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S)
    (f : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j sx.1 sy.1)
    (h : Ra_sw_closed_d (ZF.modelsKP Z) ω B Y P H')
    (pre : ∀ x, M.mem x H ↔ ∃ y, M.mem y H' ∧ Rd_entry_d x y j) :
    Ra_sw_closed_d (ZF.modelsKP Z) ω A X L H := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have g := f.s0_l I
  have tx := ja_value_trans_l K hx
  have ty := ja_value_trans_l K hy
  have cl := (ja_value_closed_l K oa hx).1
  obtain ⟨nat,code⟩ := skolem_fixed_l Z hw oa hx hy sx sy g
  have inc x (hx : M.mem x H) := ((pre x).mp hx).elim fun _ hx => f.inject.1.input_mem_of_pairMember hx.2
  refine ⟨inc,?_⟩
  intro u hu a n F l ha i hi b hb s fs x xX val
  obtain_dep ⟨v,vH,uv⟩ := (pre u).mp hu
  have fsX := fs.mono_target_l I inc
  obtain_dep ⟨t,_,st⟩ := f.inject.1.2.2 s (rd_finite_seq_mem_l Z hw cl (inc u hu) hb fsX)
  have ft := g.function_image_l k sx sy tx ty cl (nat b hb) st fsX
  have ft' := fn0_function_l k ((fn0_of_function_l k ft).retarget_l (C := H') fun l y ly => by
    have lb := ft.input_mem_of_pairMember ly
    obtain_dep ⟨z,zH,lz⟩ := fs.2.2 l lb
    obtain_dep ⟨y',yH,zy⟩ := (pre z).mp zH
    have ly' := (g.entry_l k sx sy tx ty (nat l ((hw.isOrdinal k).transitive b hb l lb)) zy st).mp lz
    exact ft.1.2 l y' y ly' ly ▸ yH)
  obtain_dep ⟨y,yY,xy⟩ := f.inject.1.2.2 x xX
  have dst := ((f.sw_graph_l Z oa hx ob hy og hl od hp sx sy uv (code a n F l ha) (nat i hi) st).1 x y xy).mp val
  exact (pre x).mpr ⟨y,h.2 v vH a n F l ha i hi b hb t ft' y yY dst,xy⟩

/-- 规范 Skolem 壳的像恰是目标层中由种子像生成的最小壳。 -/
theorem Ra_sw_hull_d.image_l (Z : M.Models ZF)
    {ω α β γ δ A X L c R B Y P d S j T T' H : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hx : Ja_value_d A α X) (ob : M.IsOrdinal β) (hy : Ja_value_d B β Y)
    (og : M.IsOrdinal γ) (hl : Ra_order_value_d A γ X L) (od : M.IsOrdinal δ) (hp : Ra_order_value_d B δ Y P)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S)
    (f : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j sx.1 sy.1)
    (h : Ra_sw_hull_d (ZF.modelsKP Z) ω A X L T H)
    (seed : ∀ y, M.mem y T' ↔ ∃ x, M.mem x T ∧ Rd_entry_d x y j) :
    ∃ H', Ra_sw_hull_d (ZF.modelsKP Z) ω B Y P T' H' ∧
      ∀ y, M.mem y H' ↔ ∃ x, M.mem x H ∧ Rd_entry_d x y j := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨J,p⟩ := ZF.exists_restriction Z I j H
  have jf := p.isSetFunctionFromTo f.inject.1 h.2.1.1
  obtain_dep ⟨H',range⟩ := ZF.exists_range_of_setFunction Z I jf.1 jf.2.1
  have im y : M.mem y H' ↔ ∃ x, M.mem x H ∧ Rd_entry_d x y j :=
    (range y).trans (exists_congr fun x => p.2 x y)
  refine ⟨H',⟨fun y hy => (im y).mpr (((seed y).mp hy).imp fun x hx => ⟨h.1 x hx.1,hx.2⟩),
    h.2.1.image_l Z hw oa hx ob hy og hl od hp sx sy f im,?_⟩,im⟩
  intro D inc cl y hy'
  let ρ : Env M 2 := ⟨Fin.cases D (fun _ => j),fun _ => D⟩
  let φ : UnarySchema 2 := {code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3))}
  have sat x : φ.denote ρ x ↔ ∃ y, M.mem y D ∧ Rd_entry_d x y j := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,rd_entry0_sat_l k.1]; rfl
  obtain_dep ⟨F,pF⟩ := ZF.separation_exists_d Z φ ρ X
  have pre x : M.mem x F ↔ ∃ y, M.mem y D ∧ Rd_entry_d x y j :=
    (pF x).trans ((and_congr_right fun _ => sat x).trans
      ⟨And.right,fun h => h.elim fun _ h => ⟨f.inject.1.input_mem_of_pairMember h.2,⟨_,h⟩⟩⟩)
  have sub : M.MemberSubset T F := by
    intro x hx
    obtain_dep ⟨y,_,xy⟩ := f.inject.1.2.2 x (h.2.1.1 x (h.1 x hx))
    exact (pre x).mpr ⟨y,inc y ((seed y).mpr ⟨x,hx,xy⟩),xy⟩
  obtain_dep ⟨x,xH,xy⟩ := (im y).mp hy'
  obtain_dep ⟨z,zD,xz⟩ := (pre x).mp (h.2.2 F sub (cl.preimage_l Z hw oa hx ob hy og hl od hp sx sy f pre) x xH)
  exact f.inject.1.1.2 x z y xz xy ▸ zD

end YesMetaZFC.SetTheory.InnerModel
