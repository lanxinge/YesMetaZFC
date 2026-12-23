import YesMetaZFC.SetTheory.LargeCardinal.Extender.TablePrefixes
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedEdge
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Limit

/-! # 由反射表直接构造良基超幂与实际临界点
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S j d i x y b δ A z D F q p μ E C J : M.Domain}
variable {T U W G N b' O K : M.Domain}

/-- 从一张反射表取出的实际超幂及其种子检验。测度族可用于所有有限支撑，
超幂的直接系统沿用无重复支撑。 -/
structure Ek_lift_d (k : M.Models KP) (ω d μ X E N j : M.Domain) : Prop where
  data : ∃ F K R c b S, Ep_source_d (kp_pair_l k) ω d K X R ∧
    Smem_d (kp_pair_l k) c X R ∧ Smem_d (kp_pair_l k) b N S ∧
    It_ultra_d (kp_pair_l k) ω d μ F c b j ∧ Eg_edge_d k ω X N j d μ F ∧
    Ek_family_d ω d μ E F ∧ Em_family_d ω d μ F ∧ Es_coherent_d (kp_pair_l k) ω d μ F ∧
    Ea_atoms_d ω d μ F ∧ En_source_d ω d μ X F

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ Ek_reflect_d.ultrapower_l (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I δ)
    (rank : V_d I δ X) (wd : M.mem ω d) (md : M.mem μ δ)
    (row : Ek_reflect_d ω A d μ X X E) : ∃ N j, Ek_lift_d k ω d μ X E N j := by
  have dm := row.1
  have om := row.2.1
  have od := om.mem dm
  have dd := reg.isCardinal.1.transitive _ md _ dm
  have wm := om.transitive _ dm _ wd
  have above := reg.isCardinal.1.transitive _ md _ wm
  haveₛ⟨K,space⟩ := ZF.fseq_space_exists_l I Z hw d
  haveₛ⟨R,src⟩ := ep_regular_source_l CM hw above reg rank dd (od.transitive _ wd) space
  have full := src.full_l Z rank
  haveₛ⟨F,_,fam⟩ := ek_family_l Z hw d μ E
  have measures := fam.measures_l Z hw full row
  have coherent := fam.coherent_l Z full row
  have atoms := fam.atoms_l Z full row
  have normal := fam.normal_l Z hw full row
  have positive := fam.positive_l Z full row hw
  have complete := fam.countable_l Z rank src reg.isLimitOrdinal (ZF.v_ordinal_mem_l I Z rank md) row
  haveₛ⟨J,O,T,D,p,G,U,q,c,C,W,system,limit,model,_,_,collapse⟩ :=
    ep_limit_exists_l CM src measures coherent complete (om.transitive _ wm)
  haveₛ⟨_,b,i,N,e,_,b',S,j,mx,hi,constants,tn,wc,bij,mn,he,_,_,_,hj,comp,_⟩ := collapse
  have ultra : It_ultra_d I ω d μ F b b' j :=
    ⟨X,R,N,S,J,O,T,D,p,G,U,q,c,C,W,i,e,mx,mn,system,limit,model,wc,bij,he,hi,constants,hj,hj.1.1.1.1,
      fun x y => (comp x y).trans ⟨And.right,fun ⟨z,xz,zy⟩ =>
        ⟨hi.1.1.input_mem_of_pairMember xz,z,xz,zy⟩⟩⟩
  have family := measures.source_l k (fun _ D _ _ => ZF.exists_powerSet Z D) X
  have coh := coherent.source_l I X
  have norm := normal.source_l X
  haveₛ⟨l,_,dl⟩ := hj.1.1.2.2 _ src.cardinal_mem
  have crit := ultra.critical_source_l Z src family coh atoms norm od om positive dm mx mn dl
  have low := ultra.support_l Z src family coh atoms norm od om mx mn dl
  have edge : Eg_edge_d k ω X N j d μ F :=
    ⟨src.generated_source_l Z,tn,ultra.delta_l Z mx mn hw src.transitive,om,dm,⟨l,crit,low⟩,
      (fillₛ ultra.hull_l via [om]),ultra.trace_l CM src mx mn family coh atoms norm od om⟩
  exact ⟨N,j,⟨⟨F,K,R,b,b',S,src,mx,mn,ultra,edge,fam,measures,coherent,atoms,norm⟩⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
