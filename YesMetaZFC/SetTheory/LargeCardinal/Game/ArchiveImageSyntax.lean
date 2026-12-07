import YesMetaZFC.SetTheory.LargeCardinal.Game.ArchiveImage
import YesMetaZFC.SetTheory.LargeCardinal.Game.ArchiveSyntax

/-! # 同一原档案五坐标像的完整一阶公式

一次量化十三项原行、五十四项原存档、行码及锥腿。公式保留原档案索引、
节点、完整存档与五个实际像，供背景替换收集指定分支中的真实节点列。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

set_predicate Tg_archive_image_native_d / tg_archive_image_m (D P m i v:5) in M satisfies tg_archive_image_read_l :=
  ⟪∃ q : 69, esp_entry(m, q[67] , D) ∧ rt_tuple_sat_l(selectₛ(q, fun (i : Fin 13) => i.castAdd 56) , q[67]) ∧ esp_eq(q[0] , i) ∧
    tg_saved_code_sat_l(q[2] , q[3] , q[4] , q[8] , q[9] , selectₛ(q, fun (i : Fin 54) => Fin.natAdd 13 (i.castAdd 2))) ∧ esp_entry(i, q[68] , P) ∧
    ⋀ᶠ a : 5, esp_entry(q[⌜Fin.natAdd 13 (([22,19,40,41,42].get a : Fin 54).castAdd 2)⌝ₛ] , v[a] , q[68])⟫

@[simp] theorem tg_archive_image_closed_l {d} (D P m i : Term d) (v : Fin 5 → Term d)
    (hD : D.freeSupport = []) (hP : P.freeSupport = []) (hm : m.freeSupport = [])
    (hi : i.freeSupport = []) (hv : ∀ a, (v a).freeSupport = []) : (tg_archive_image_m D P m i v).FreeClosed := by
  simp -implicitDefEqProofs [hD, hP, hm, hi, hv]

theorem tg_archive_image_sat_l (hE : Extensional M) {d} (ρ : Env M d)
    (D P m i : Term d) (v : Fin 5 → Term d) :
    Formula.satisfies ρ (tg_archive_image_m D P m i v) ↔
      Tg_archive_image_d (D.eval ρ) (P.eval ρ) (m.eval ρ) (i.eval ρ) (fun a => (v a).eval ρ) := by
  rw [tg_archive_image_read_l hE]
  constructor
  · rintro ⟨u,entry,pack,index,code,leg,images⟩
    refine_pack ⟨u 67,Tg_archive_row_d.from_values_d (fun k => u (k.castAdd 56)),entry,?_,index,
      (fun k => u (Fin.natAdd 13 (k.castAdd 2))),code,u 68,leg,images⟩
    exact Eq.mpr (congrArg (fun w => Rt_tuple_d (M := M) w (u 67)) (Tg_archive_row_d.values_from_l _)) pack
  · rintro ⟨r,row,entry,pack,index,w,code,j,leg,images⟩
    let tail : Fin 56 → M.Domain := Fin.addCases (m := 54) (n := 2) (motive := fun _ => M.Domain)
      w (fun k : Fin 2 => [r,j].get k)
    let u : Fin 69 → M.Domain := Fin.addCases (m := 13) (n := 56) (motive := fun _ => M.Domain) row.values_d tail
    have rs : (fun k : Fin 13 => u (k.castAdd 56)) = row.values_d :=
      funext (fun k => Fin.addCases_left (m := 13) (n := 56) (motive := fun _ => M.Domain)
        (left := row.values_d) (right := tail) k)
    have ws : (fun k : Fin 54 => u (Fin.natAdd 13 (k.castAdd 2))) = w := by
      funext k
      simp only [u,tail,Fin.addCases_right,Fin.addCases_left]
    refine_pack ⟨u,entry,?_,index,?_,leg,?_⟩
    · exact Eq.mpr (congrArg (fun v => Rt_tuple_d v r) rs) pack
    · exact Eq.mpr (congrArg (fun w => Tg_saved_code_d (u 2) (u 3) (u 4) (u 8) (u 9) w) ws) code
    · exact Eq.mpr (congrArg (fun w => ∀ a : Fin 5,
        Rd_entry_d (w ([22,19,40,41,42].get a)) ((v a).eval ρ) j) ws) images

set_predicate Tg_archive_row_image_d / tg_archive_row_image_m (D P i r) in M :=
  ⟪∃ m, ∃ v : 5, tg_archive_image_sat_l(D, P, m, i, v) ∧ rt_tuple_sat_l(v, r)⟫

@[simp] theorem tg_archive_row_image_closed_l {d} (D P i r : Term d)
    (hD : D.freeSupport = []) (hP : P.freeSupport = []) (hi : i.freeSupport = []) (hr : r.freeSupport = []) :
    (tg_archive_row_image_m D P i r).FreeClosed := by
  simp -implicitDefEqProofs [hD, hP, hi, hr]

end YesMetaZFC.SetTheory.LargeCardinal
