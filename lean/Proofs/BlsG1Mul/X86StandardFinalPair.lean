import Proofs.BlsG1Mul.X86BoundaryReplay
import Proofs.BlsG1Mul.X86StandardChildPhases
import Proofs.BlsG1Mul.X86StandardFinalReady

namespace Crypto.BlsG1Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event byteView savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Double (pointRegion pointValue coordinates)
open EthLib.Cryptography.Bls (G1 Fp)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

structure FinalChildPost (s t : Cpu) (next : Val) (p : G1 Fp) : Prop where
  pc : t.rip = next
  sp : t.regs.get .rsp = s.regs.get .rsp
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  live : t.ms = none
  output : pointValue (byteView t.mem) (s.regs.get .rbx) = coordinates p
  frame : ∀ addr, ¬(childWorkspace (s.regs.get .rsp)).Contains addr →
    ¬(pointRegion (s.regs.get .rbx)).Contains addr → (byteView t.mem).cells addr = (byteView s.mem).cells addr

def finalSiteCount := finalArguments.length + 1 + Crypto.BlsG1Add.Standard.X86_64.scalarMulTraceBound

namespace AddChild
open Crypto.BlsG1Add.Standard.X86_64 (SamePublic SerialResult firstPoint secondPoint)
open Crypto.BlsG1Add.X86_64 (layout)

private theorem final_post {base : Val} {s t : Cpu} {outer : Authority}
    (site : Site base outer s 667#64) {p q : G1 Fp}
    (c : Crypto.BlsG1Add.Standard.X86_64.Invocation (addBase base))
    (eq : c.cpu = finalEntry base s)
    (first : pointValue (byteView c.cpu.mem) (layout c.cpu).first = coordinates p)
    (second : pointValue (byteView c.cpu.mem) (layout c.cpu).second = coordinates q)
    (result : SerialResult c t) : FinalChildPost s t (base+687#64) (p.add q) := by
  have layouts := final_layouts base s site.live
  let arg := final_call_frame base s site.live site.work.valid
  have sp := final_entry_sp base s site.live
  refine ⟨?_,?_,?_,result.live,?_,?_⟩
  · rw [result.pc,eq,final_entry_link base s site.live]
  · rw [result.sp,eq,sp]; bv_omega
  · intro i
    rw [result.saved i,eq,final_entry_saved base s site.live i]
  · have v := result.answer
    have a := (Crypto.BlsG1Mul.decoded_point first).2
    have b := (Crypto.BlsG1Mul.decoded_point second).2
    unfold Crypto.BlsG1Add.reference firstPoint secondPoint at v
    rw [a,b,eq,layouts.2.2.2.2] at v
    exact v
  · intro addr outside outsideOutput
    have unstack : ¬(Crypto.BlsG1Add.Standard.X86_64.stackRegion c.cpu).Contains addr := by
      rw [eq,layouts.1]
      exact fun h => outside ((workspace_regions_inside _ site.work.valid).1 addr h)
    have undst : ¬(pointRegion (layout c.cpu).destination).Contains addr := by
      rw [eq,layouts.2.2.2.2]
      exact outsideOutput
    have same := result.frame addr unstack undst
    have cells : (byteView t.mem).cells addr = (byteView c.cpu.mem).cells addr := by
      simp only [byteView, Arm64.Memory.ofFn, same]
    rw [eq] at cells
    exact cells.trans (arg addr (fun h => outside ((workspace_regions_inside _ site.work.valid).2.2.1 addr h)))

theorem final_pair {base : Val} {authS authT : Authority} (s t : Cpu) (p q u v : G1 Fp)
    (siteS : Site base authS s 667#64) (siteT : Site base authT t 667#64)
    (imageS : ImageResources base authS s) (imageT : ImageResources base authT t)
    (outS : FinalOutput base authS s) (outT : FinalOutput base authT t)
    (poolS : PoolResources base authS s s) (poolT : PoolResources base authT t t)
    (target : canonical (addBase base) = true) (link : canonical (base+687#64) = true)
    (leftS : pointValue (byteView s.mem) (s.regs.get .rsp) = coordinates p)
    (leftT : pointValue (byteView t.mem) (t.regs.get .rsp) = coordinates u)
    (rightS : pointValue (byteView s.mem) (s.regs.get .rsp+144#64) = coordinates q)
    (rightT : pointValue (byteView t.mem) (t.regs.get .rsp+144#64) = coordinates v)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (dest : s.regs.get .rbx = t.regs.get .rbx) :
    ∃ x y events, LinkedReplay (family base) authS s events x ∧ LinkedReplay (family base) authT t events y ∧
      FinalChildPost s x (base+687#64) (p.add q) ∧
      FinalChildPost t y (base+687#64) (u.add v) ∧ events.length = finalSiteCount := by
  have headS := final_site s siteS.pc siteS.live target siteS.code siteS.access (site_slot siteS.work)
  have headT := final_site t siteT.pc siteT.live target siteT.code siteT.access (site_slot siteT.work)
  obtain ⟨a,eqA,heldA,lA,rA⟩ := final_ready base authS s siteS.live p q siteS.work imageS outS poolS link leftS rightS
  obtain ⟨b,eqB,heldB,lB,rB⟩ := final_ready base authT t siteT.live u v siteT.work imageT outT poolT link leftT rightT
  have same : SamePublic a.cpu b.cpu := by
    rw [eqA,eqB]
    have hs := final_layouts base s siteS.live
    have ht := final_layouts base t siteT.live
    refine ⟨rfl,?_,?_,?_,?_,?_⟩
    · rw [final_entry_sp base s siteS.live,final_entry_sp base t siteT.live,sp]
    · change (layout (finalEntry base s)).first = (layout (finalEntry base t)).first
      rw [hs.2.2.1,ht.2.2.1,sp]
    · change (layout (finalEntry base s)).second = (layout (finalEntry base t)).second
      rw [hs.2.2.2.1,ht.2.2.2.1,sp]
    · change (layout (finalEntry base s)).destination = (layout (finalEntry base t)).destination
      rw [hs.2.2.2.2,ht.2.2.2.2,dest]
    · rw [final_entry_link base s siteS.live,final_entry_link base t siteT.live]
  obtain ⟨x,y,tail,pathA,pathB,vA,vB,count⟩ := add_child_pair a b heldA heldB same
  rw [eqA] at pathA
  rw [eqB] at pathB
  refine ⟨x,y,finalHead s ++ tail,headS.append pathA,?_,final_post siteS a eqA lA rA vA,final_post siteT b eqB lB rB vB,?_⟩
  case refine_2 => simp only [finalSiteCount,finalHead,List.length_append,parent_trace_length,List.length_singleton,count]
  rw [final_head_public s t siteS.live siteT.live (siteS.pc.trans siteT.pc.symm) sp]
  exact headT.append pathB

end AddChild

#print axioms AddChild.final_pair
end Crypto.BlsG1Mul.Standard.X86_64
