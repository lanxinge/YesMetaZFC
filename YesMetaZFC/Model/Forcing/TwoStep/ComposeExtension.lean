import YesMetaZFC.Model.Forcing.TwoStep.Names.Isomorphism
import YesMetaZFC.Model.Forcing.TwoStep.Names.Check
import YesMetaZFC.Model.Forcing.Boolean.DenseGround
import YesMetaZFC.Model.Forcing.Truth.ClosedTruth

/-! # 任意两次泛型扩张的组合

先限制第二阶段到正条件，随后从其原名称装配二步偏序。组合扩张的同构
逐个保留地模型的规范值，两次力迫的排除值可以任意指定。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

private theorem positive_extension_l (Z : M.Models ZF) {B R z : M.Domain} (O : Cond_order_d M B R z)
    {G} (gen : Generic_d M B R z G) : ∃ P S H,
    Cond_order_d M P S P ∧ Generic_d M P S P H ∧
    Miso_over_d (extension_l M Z P S P H) (extension_l M Z B R z G)
      (Gval_d M P S P H) (Gval_d M B R z G) := by
  let K := ZF.modelsKP Z
  obtain ⟨Z₀, hZ₀⟩ := KP.exists_singleton K z
  obtain ⟨P, hP⟩ := KP.difference_exists_d K Z₀ B
  have pos p : M.mem p P ↔ M.mem p B ∧ p ≠ z := (hP p).trans (and_congr_right fun _ => not_congr (hZ₀ p))
  have pre : Preord_d M P R := ⟨fun p hp => O.refl p ((pos p).mp hp).1,
    fun p q r hp hq hr => O.trans p q r ((pos p).mp hp).1 ((pos q).mp hq).1 ((pos r).mp hr).1⟩
  obtain_dep ⟨S, rel, L, _, _⟩ := preord_order_l Z pre
  obtain_dep ⟨F, idF, embed⟩ := reg_embed_id_l Z L
  have map : Dmap_d P S P B R z F := dmap_of_order_l O embed.total
    (fun p q pq => ⟨⟨(embed.domain p q pq).1, (embed.domain p q pq).2.1⟩, by
      obtain_dep ⟨hp, _, eq⟩ := (idF p q).mp pq
      subst q
      exact (pos p).mp hp⟩) embed.functional
    (fun p q x y px qy => by
      obtain_dep ⟨hp, _, ex⟩ := (idF p x).mp px
      obtain_dep ⟨hq, _, ey⟩ := (idF q y).mp qy
      subst x y
      exact ⟨fun h => (rel p q).mpr ⟨hp, hq, h⟩, fun h => ((rel p q).mp h).2.2⟩)
    (fun q hq nz => ⟨q, q, (idF q q).mpr ⟨(pos q).mpr ⟨hq, nz⟩,
      fun eq => KP.mem_irrefl_d K P (eq ▸ (pos q).mpr ⟨hq, nz⟩), rfl⟩, O.refl q hq⟩)
  obtain ⟨b, hb⟩ := gen.inhabited
  have regular := map.regular_l O
  have small := reg_generic_l L O Z regular gen (regular.dense_hit_l Z O gen hb (fun q hq => map.dense q hq.1 hq.2.1))
  exact_pack ⟨P, S, Pull_generic_d M F G, L, small, map.ground_l Z L O gen⟩

/-- 将同一地模型上的两次实际泛型扩张装配为一次集合力迫扩张。 -/
theorem two_step_extension_over_l (Z : M.Models ZF) {B R z : M.Domain} (O : Cond_order_d M B R z)
    {G} (gen : Generic_d M B R z G) {b} (hb : G b)
    (j : M.Domain → (extension_l M Z B R z G).Domain)
    (checks : ∀ a t, Check_d M b a t → Qval_d M B R z G t (j a))
    {D J w : (extension_l M Z B R z G).Domain}
    (L : Cond_order_d (extension_l M Z B R z G) D J w)
    {H} (small : Generic_d (extension_l M Z B R z G) D J w H) :
    ∃ C S V, Cond_order_d M C S C ∧ Generic_d M C S C V ∧
      Miso_over_d (extension_l M Z C S C V)
        (extension_l (extension_l M Z B R z G) (preserves_zf_l O Z gen) D J w H)
        (Gval_d M C S C V) (fun a => Gval_d _ D J w H (j a)) := by
  let E := extension_l M Z B R z G
  have ZE := preserves_zf_l O Z gen
  obtain_dep ⟨Q, T, U, K, generic, trim⟩ := positive_extension_l ZE L small
  obtain_dep ⟨A, nA, vA⟩ := value_name_l Q
  obtain_dep ⟨D₀, nD, vD⟩ := value_name_l T
  let φ : Formula 1 2 := preord_m (.bound 0) (.bound 1)
  have fc : φ.FreeClosed := preord_m_freeClosed _ _ rfl rfl
  have pre := (preord_sat_l ZE.1 (ord_env_l E Q T) (.bound 0) (.bound 1)).mpr ⟨K.refl, K.trans⟩
  obtain_dep ⟨p, hp, force⟩ := (forcing_closed_truth_l Z O gen φ fc (ord_env_l M A D₀) (ord_env_l E Q T)
    (Fin.cases vA (Fin.cases vD (fun i => i.elim0)))).mpr pre
  obtain_dep ⟨W, C, S, _, step, order⟩ := two_step_l O Z nA nD (gen.proper p hp).1 force
  have composed := (two_step_compose_l O Z gen step order hp vA vD generic).1
  obtain_dep ⟨f, values, mem, inj, onto⟩ := two_step_iso_l O Z gen step order vA vD
    (fun _ _ _ _ => Iff.rfl) K generic hp
  have iso : Miso_over_d (extension_l M Z C S C (Compose_generic_d M B R z C G U))
      (extension_l E ZE Q T Q U) (Gval_d M C S C (Compose_generic_d M B R z C G U))
      (fun a => Gval_d E Q T Q U (j a)) :=
    ⟨f, mem, inj, onto, curry_ground_l O Z gen step K generic composed f values inj hb j checks⟩
  exact_pack ⟨C, S, _, order, composed, iso.trans_l (trim.comp_l j)⟩

end YesMetaZFC.Model.Forcing.Internal
