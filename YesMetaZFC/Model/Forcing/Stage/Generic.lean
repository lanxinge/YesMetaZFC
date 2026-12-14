import YesMetaZFC.Model.Forcing.Stage.Reduction

/-! # 局部阶段映射下泛型滤子的回拉

把源集合的阶段像向下闭包为实际目标集合。约减保证所需稠密性，包括两个源
条件的共同加强要求。目标泛型命中像后，回拉满足全部泛型条件；完全嵌入的像自动被命中。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {P R z Q S w F : M.Domain}

noncomputable def Pull_generic_d (M : SetTheory.Structure.{u}) (F : M.Domain) (V : M.Domain → Prop) (p : M.Domain) : Prop :=
  ∃ q, Entry_d M p q F ∧ V q

theoremₛ image_down_set_l (hZF : M.Models ZF) (F Q S D : M.Domain) : ∃ E, ∀ x,
    M.mem x E ↔ M.mem x Q ∧ ∃ p y, M.mem p D ∧ Entry_d M p y F ∧ Entry_d M x y S := by
  obtainₛ E, hE := ⟪x ∈ Q | ∃ y z, y ∈ D ∧ entry_sat_l(y, z, F) ∧ entry_sat_l(x, z, S)⟫
  exact ⟨E, hE⟩

private theoremₛ image_down_dense_l (O : Cond_order_d M P R z) (L : Cond_order_d M Q S w)
    (h : Reg_map_d M P R z Q S w F) {p q D E} (hpq : Entry_d M p q F)
    (hE : ∀ x, M.mem x E ↔ M.mem x Q ∧ ∃ a b, M.mem a D ∧ Entry_d M a b F ∧ Entry_d M x b S)
    (hd : Dense_d M P R z (fun a => M.mem a D) p) : Dense_d M Q S w (fun x => M.mem x E) q := by
  intro x hx
  obtain_dep ⟨r, hr, hred⟩ := reg_reduce_below_l O L h hx.1 hx.2.1 hpq hx.2.2
  obtain_dep ⟨a, ha, haD⟩ := hd r hr
  obtain ⟨b, hab⟩ := h.total a ha.1 ha.2.1
  obtain_dep ⟨y, hy, hyb⟩ := hred a b hab ha.2.2
  exact ⟨y, hy, (hE y).mpr ⟨hy.1, a, b, haD, hab, hyb⟩⟩

/-- 完全嵌入的像被任意目标泛型命中。 -/
theoremₛ Reg_embed_d.pull_inhabited_l (h : Reg_embed_d M P R z Q S w F)
    (O hZF)
    {V} (generic : Generic_d M Q S w V) : ∃ p, Pull_generic_d M F V p := by
  obtain ⟨x,hx⟩ := generic.inhabited
  obtain ⟨E,members⟩ := image_down_set_l hZF F Q S P
  obtain_dep ⟨y,hy,yE⟩ := generic.meets x hx E (by
    intro q hq
    obtain_dep ⟨r,hr,nz,red⟩ := h.reduction q hq.1 hq.2.1
    obtain ⟨v,rv⟩ := h.total r hr nz
    obtain_dep ⟨s,hs,sv⟩ := red r v rv (O.refl r hr)
    exact ⟨s,hs,(members s).mpr ⟨hs.1,r,v,hr,rv,sv⟩⟩)
  obtain_dep ⟨_,p,q,_,pq,yq⟩ := (members y).mp yE
  exact ⟨p,q,pq,generic.upward y q hy (h.domain p q pq).2.2.1 yq⟩

/-- 命中局部映射的目标泛型回拉为源泛型，满足全部内部稠密要求。 -/
theoremₛ reg_generic_l (O L hZF) (h : Reg_map_d M P R z Q S w F)
    {V} (hV : Generic_d M Q S w V) (inhabited : ∃ p, Pull_generic_d M F V p) :
    Generic_d M P R z (Pull_generic_d M F V) := by
  have accept {x D E} (hx : V x)
      (hE : ∀ x, M.mem x E ↔ M.mem x Q ∧ ∃ p y, M.mem p D ∧ Entry_d M p y F ∧ Entry_d M x y S)
      (hd : Dense_d M Q S w (fun y => M.mem y E) x) : ∃ p, Pull_generic_d M F V p ∧ M.mem p D := by
    obtain_dep ⟨q, hq, hqE⟩ := hV.meets x hx E hd
    obtain_dep ⟨_, p, y, hpD, hpy, hqy⟩ := (hE q).mp hqE
    exact ⟨p, ⟨y, hpy, hV.upward q y hq (h.domain p y hpy).2.2.1 hqy⟩, hpD⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro p ⟨q, hpq, _⟩
    exact ⟨(h.domain p q hpq).1, (h.domain p q hpq).2.1⟩
  · exact inhabited
  · rintro p q ⟨x, hpx, hx⟩ hq hpq
    have hqz : q ≠ z := fun hz => (h.domain p x hpx).2.1 (O.zero p (h.domain p x hpx).1 (hz ▸ hpq))
    obtain ⟨y, hqy⟩ := h.total q hq hqz
    exact ⟨y, hqy, by balance [hV.upward, (h.domain q y hqy).2.2.1, h.mono]⟩
  · rintro p q ⟨x, hpx, hx⟩ ⟨y, hqy, hy⟩
    obtain_dep ⟨u, hu, hux, huy⟩ := hV.directed x y hx hy
    obtainₛ D, hD' := ⟪r ∈ P | Below_d(P, R, z, r, p) ∧ entry_sat_l(r, q, R)⟫
    have hD r : M.mem r D ↔ Below_d M P R z r p ∧ Entry_d M r q R :=
      (hD' r).trans ⟨And.right, fun h => ⟨h.1.1, h⟩⟩
    obtain ⟨E, hE⟩ := image_down_set_l hZF F Q S D
    obtain_dep ⟨r, hr, hrD⟩ := accept hu hE (by
      intro v hv
      have hvx := L.trans v u x hv.1 (hV.proper u hu).1 (h.domain p x hpx).2.2.1 hv.2.2 hux
      have hvy := L.trans v u y hv.1 (hV.proper u hu).1 (h.domain q y hqy).2.2.1 hv.2.2 huy
      obtain_dep ⟨a, ha, hred⟩ := reg_reduce_below_l O L h hv.1 hv.2.1 hpx hvx
      obtain_dep ⟨b, hb, hbq, hred'⟩ := red_refine_l O L h hv.1 ha.1 ha.2.1 hred hqy hvy
      have hbD := (hD b).mpr ⟨below_trans_l O (h.domain p x hpx).1 hb ha, hbq⟩
      obtain ⟨c, hbc⟩ := h.total b hb.1 hb.2.1
      obtain_dep ⟨j, hj, hjc⟩ := hred' b c hbc (O.refl b hb.1)
      exact ⟨j, hj, (hE j).mpr ⟨hj.1, b, c, hbD, hbc, hjc⟩⟩)
    exact ⟨r, hr, ((hD r).mp hrD).1.2.2, ((hD r).mp hrD).2⟩
  · rintro p ⟨q, hpq, hq⟩ D hd
    obtain ⟨E, hE⟩ := image_down_set_l hZF F Q S D
    balance [accept, image_down_dense_l]

end YesMetaZFC.Model.Forcing.Internal
