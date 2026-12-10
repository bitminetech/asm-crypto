import Proofs.BlsG1Mul.X86StandardCallPublic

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

structure ChildPost (s t : Cpu) (next dst : Val) (p : G1 Fp) : Prop where
  pc : t.rip = next
  sp : t.regs.get .rsp = s.regs.get .rsp
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  live : t.ms = none
  output : pointValue (byteView t.mem) dst = coordinates p
  frame : ∀ addr, ¬(childWorkspace (s.regs.get .rsp)).Contains addr → (byteView t.mem).cells addr = (byteView s.mem).cells addr

structure Site (base : Val) (auth : Authority) (s : Cpu) (offset : Val) : Prop where
  pc : s.rip = base+offset
  live : s.ms = none
  code : loaded instructions base s
  access : CodeAuthority instructions base auth
  work : Workspace auth (s.regs.get .rsp)

theorem site_slot {s : Cpu} {auth : Authority} (work : Workspace auth (s.regs.get .rsp)) :
    ∀ p, DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p → canonical p = true ∧ auth.writable p := by
  rintro _ ⟨j, hj, rfl⟩
  have contains := caller_region_contains_offset _ (workspace_regions_valid _ work.valid).2.2.1 j hj
  exact work.write _ ((workspace_regions_inside _ work.valid).2.2.1 _ contains)

private theorem count_trace (ops : List Instr) (s : Cpu) :
    (parentTrace ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [parentTrace,List.length_cons,ih]

def doubleSiteCount := doubleArgs.length + 1 + Crypto.BlsG1Double.Standard.X86_64.traceBound
def addSiteCount := addArgs.length + 1 + Crypto.BlsG1Add.Standard.X86_64.scalarMulTraceBound

namespace DoubleChild
open Crypto.BlsG1Double.Standard.X86_64 (layout SamePublic SerialResult)

private theorem post {base : Val} {s t : Cpu} {outer : Authority}
    (site : Site base outer s 196#64) {p : G1 Fp}
    (c : Crypto.BlsG1Double.Standard.X86_64.Invocation (doubleBase base))
    (eq : c.cpu = doubleEntry base s)
    (input : pointValue (byteView c.cpu.mem) (layout c.cpu).source = coordinates p)
    (result : SerialResult c t) : ChildPost s t (base+213#64) (s.regs.get .rsp+288#64) p.double := by
  have layouts := child_layouts base s site.live
  let arg := DoubleChild.call_frame base s site.live site.work.valid
  have args := double_args_effect s site.live
  have sp : (doubleEntry base s).regs.get .rsp = s.regs.get .rsp-8#64 := by
    simp (config := {decide := true}) [doubleEntry,called,Regs.get_set_same,args.stack]
  refine ⟨?_,?_,?_,result.caller.live,?_,?_⟩
  · rw [result.caller.pc,eq,double_entry_link base s site.live]
  · rw [result.caller.stack,eq,sp]; bv_omega
  · intro i
    rw [result.caller.saved i,eq,double_entry_saved base s site.live i]
  · have v := result.value
    rw [Crypto.BlsG1Double.reference, (Crypto.BlsG1Mul.decoded_point input).2,eq,layouts.2.2.2.1] at v
    exact v
  · intro addr outside
    have unstack : ¬(Crypto.BlsG1Double.Standard.X86_64.stackRegion c.cpu).Contains addr := by
      rw [eq,layouts.1]
      exact fun h => outside ((workspace_regions_inside _ site.work.valid).2.1 addr h)
    have undst : ¬(pointRegion (layout c.cpu).destination).Contains addr := by
      rw [eq,layouts.2.2.2.1]
      exact fun h => outside ((workspace_regions_inside _ site.work.valid).2.2.2.2.2 addr h)
    have same := result.outside addr unstack undst
    have cells : (byteView t.mem).cells addr = (byteView c.cpu.mem).cells addr := by
      simp only [byteView, Arm64.Memory.ofFn, same]
    rw [eq] at cells
    exact cells.trans (arg addr (fun h => outside ((workspace_regions_inside _ site.work.valid).2.2.1 addr h)))

theorem pair {base : Val} {authS authT : Authority} (s t : Cpu) (p q : G1 Fp)
    (siteS : Site base authS s 196#64) (siteT : Site base authT t 196#64)
    (imageS : ImageResources base authS s) (imageT : ImageResources base authT t)
    (poolS : PoolResources base authS s s) (poolT : PoolResources base authT t t)
    (target : canonical (doubleBase base) = true) (link : canonical (base+213#64) = true)
    (pointS : pointValue (byteView s.mem) (s.regs.get .rsp) = coordinates p)
    (pointT : pointValue (byteView t.mem) (t.regs.get .rsp) = coordinates q)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ x y events, LinkedReplay (family base) authS s events x ∧ LinkedReplay (family base) authT t events y ∧
      ChildPost s x (base+213#64) (s.regs.get .rsp+288#64) p.double ∧
      ChildPost t y (base+213#64) (t.regs.get .rsp+288#64) q.double ∧ events.length = doubleSiteCount := by
  obtain ⟨headS, pcS, spS, inS, outS⟩ := double_site s siteS.pc siteS.live target siteS.code siteS.access (site_slot siteS.work)
  obtain ⟨headT, pcT, spT, inT, outT⟩ := double_site t siteT.pc siteT.live target siteT.code siteT.access (site_slot siteT.work)
  obtain ⟨a,eqA,heldA,vA⟩ := ready base authS s siteS.live p siteS.work imageS poolS link pointS
  obtain ⟨b,eqB,heldB,vB⟩ := ready base authT t siteT.live q siteT.work imageT poolT link pointT
  have same : SamePublic a.cpu b.cpu := by
    rw [eqA,eqB]
    refine ⟨pcS.trans pcT.symm,?_,?_,?_,?_⟩
    · rw [spS,spT,sp]
    · rw [inS,inT,sp]
    · rw [outS,outT,sp]
    · rw [double_entry_link base s siteS.live,double_entry_link base t siteT.live]
  obtain ⟨x,y,tail,pathA,pathB,rA,rB,count⟩ := double_child_pair a b heldA heldB same
  rw [eqA] at pathA
  rw [eqB] at pathB
  refine ⟨x,y,doubleHead s ++ tail,headS.append pathA,?_,post siteS a eqA vA rA,post siteT b eqB vB rB,?_⟩
  case refine_2 => simp only [doubleHead,doubleSiteCount,List.length_append,count_trace,List.length_singleton,count]
  rw [double_head_public s t siteS.live siteT.live (siteS.pc.trans siteT.pc.symm) sp]
  exact headT.append pathB

end DoubleChild

namespace AddChild
open Crypto.BlsG1Add.Standard.X86_64 (SamePublic SerialResult firstPoint secondPoint)
open Crypto.BlsG1Add.X86_64 (layout)

private theorem post {base : Val} {s t : Cpu} {outer : Authority}
    (site : Site base outer s 458#64) {p q : G1 Fp}
    (c : Crypto.BlsG1Add.Standard.X86_64.Invocation (addBase base))
    (eq : c.cpu = addEntry base s)
    (first : pointValue (byteView c.cpu.mem) (layout c.cpu).first = coordinates p)
    (second : pointValue (byteView c.cpu.mem) (layout c.cpu).second = coordinates q)
    (result : SerialResult c t) : ChildPost s t (base+483#64) (s.regs.get .rsp) (p.add q) := by
  have layouts := child_layouts base s site.live
  let arg := AddChild.call_frame base s site.live site.work.valid
  have args := add_args_effect s site.live
  have sp : (addEntry base s).regs.get .rsp = s.regs.get .rsp-8#64 := by
    simp (config := {decide := true}) [addEntry,called,Regs.get_set_same,args.stack]
  refine ⟨?_,?_,?_,result.live,?_,?_⟩
  · rw [result.pc,eq,add_entry_link base s site.live]
  · rw [result.sp,eq,sp]; bv_omega
  · intro i
    rw [result.saved i,eq,add_entry_saved base s site.live i]
  · have v := result.answer
    have a := (Crypto.BlsG1Mul.decoded_point first).2
    have b := (Crypto.BlsG1Mul.decoded_point second).2
    unfold Crypto.BlsG1Add.reference firstPoint secondPoint at v
    rw [a,b,eq,layouts.2.2.2.2.2.2.2.2] at v
    exact v
  · intro addr outside
    have unstack : ¬(Crypto.BlsG1Add.Standard.X86_64.stackRegion c.cpu).Contains addr := by
      rw [eq,layouts.2.2.2.2.1]
      exact fun h => outside ((workspace_regions_inside _ site.work.valid).1 addr h)
    have undst : ¬(pointRegion (layout c.cpu).destination).Contains addr := by
      rw [eq,layouts.2.2.2.2.2.2.2.2]
      exact fun h => outside ((workspace_regions_inside _ site.work.valid).2.2.2.1 addr h)
    have same := result.frame addr unstack undst
    have cells : (byteView t.mem).cells addr = (byteView c.cpu.mem).cells addr := by
      simp only [byteView, Arm64.Memory.ofFn, same]
    rw [eq] at cells
    exact cells.trans (arg addr (fun h => outside ((workspace_regions_inside _ site.work.valid).2.2.1 addr h)))

theorem pair {base : Val} {authS authT : Authority} (s t : Cpu) (p q u v : G1 Fp)
    (siteS : Site base authS s 458#64) (siteT : Site base authT t 458#64)
    (imageS : ImageResources base authS s) (imageT : ImageResources base authT t)
    (poolS : PoolResources base authS s s) (poolT : PoolResources base authT t t)
    (target : canonical (addBase base) = true) (link : canonical (base+483#64) = true)
    (leftS : pointValue (byteView s.mem) (s.regs.get .rsp+288#64) = coordinates p)
    (leftT : pointValue (byteView t.mem) (t.regs.get .rsp+288#64) = coordinates u)
    (rightS : pointValue (byteView s.mem) (s.regs.get .rsp+144#64) = coordinates q)
    (rightT : pointValue (byteView t.mem) (t.regs.get .rsp+144#64) = coordinates v)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ x y events, LinkedReplay (family base) authS s events x ∧ LinkedReplay (family base) authT t events y ∧
      ChildPost s x (base+483#64) (s.regs.get .rsp) (p.add q) ∧
      ChildPost t y (base+483#64) (t.regs.get .rsp) (u.add v) ∧ events.length = addSiteCount := by
  obtain ⟨headS, pcS, spS, leftS', rightS', outS⟩ := add_site s siteS.pc siteS.live target siteS.code siteS.access (site_slot siteS.work)
  obtain ⟨headT, pcT, spT, leftT', rightT', outT⟩ := add_site t siteT.pc siteT.live target siteT.code siteT.access (site_slot siteT.work)
  obtain ⟨a,eqA,heldA,lA,rA⟩ := ready base authS s siteS.live p q siteS.work imageS poolS link leftS rightS
  obtain ⟨b,eqB,heldB,lB,rB⟩ := ready base authT t siteT.live u v siteT.work imageT poolT link leftT rightT
  have same : SamePublic a.cpu b.cpu := by
    rw [eqA,eqB]
    refine ⟨pcS.trans pcT.symm,?_,?_,?_,?_,?_⟩
    · rw [spS,spT,sp]
    · rw [leftS',leftT',sp]
    · rw [rightS',rightT',sp]
    · rw [outS,outT,sp]
    · rw [add_entry_link base s siteS.live,add_entry_link base t siteT.live]
  obtain ⟨x,y,tail,pathA,pathB,vA,vB,count⟩ := add_child_pair a b heldA heldB same
  rw [eqA] at pathA
  rw [eqB] at pathB
  refine ⟨x,y,addHead s ++ tail,headS.append pathA,?_,post siteS a eqA lA rA vA,post siteT b eqB lB rB vB,?_⟩
  case refine_2 => simp only [addHead,addSiteCount,List.length_append,count_trace,List.length_singleton,count]
  rw [add_head_public s t siteS.live siteT.live (siteS.pc.trans siteT.pc.symm) sp]
  exact headT.append pathB

end AddChild

#print axioms DoubleChild.pair
#print axioms AddChild.pair
end Crypto.BlsG1Mul.Standard.X86_64
