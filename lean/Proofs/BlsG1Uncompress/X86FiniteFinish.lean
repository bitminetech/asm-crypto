import Proofs.BlsG1Uncompress.X86OutputReplay
import Proofs.BlsG1Uncompress.X86OneReplay

set_option maxRecDepth 30000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority replay_observes)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)

theorem one_profile_checked (fast : Bool) (site : OneSite) :
    checkFragmentIn (profileWrapperBytes fast) site.offset site.code = true := by
  cases fast <;> cases site <;> decide +kernel

theorem profile_one_paired (fast : Bool) (site : OneSite) {base : Val}
    {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + BitVec.ofNat 64 site.offset) (pcB : b.rip = base + BitVec.ofNat 64 site.offset)
    (imageA : loaded (profileWrapperBytes fast) base a) (imageB : loaded (profileWrapperBytes fast) base b)
    (codeA : CodeAuthority (profileWrapperBytes fast) base rightsA)
    (codeB : CodeAuthority (profileWrapperBytes fast) base rightsB)
    (liveA : a.ms = none) (liveB : b.ms = none)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp) (sameOutput : a.regs.get .rbp = b.regs.get .rbp)
    (grantsA : DataGrants rightsA site.code a) (grantsB : DataGrants rightsB site.code b) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (execute site.code a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute site.code b) := by
  obtain ⟨eventsA, runA⟩ := wrapper_replay_image (one_profile_checked fast site) pcA imageA codeA grantsA
    (one_replay_frame site base a liveA pcA).2.2.1
  obtain ⟨eventsB, runB⟩ := wrapper_replay_image (one_profile_checked fast site) pcB imageB codeB grantsB
    (one_replay_frame site base b liveB pcB).2.2.1
  have matched : eventsA = eventsB := by
    rw [replay_observes runA, replay_observes runB,
      one_observations_public site base a b pcA pcB liveA liveB sameStack sameOutput]
  exact ⟨eventsA, profile_wrapper_linked runA, profile_wrapper_linked (matched.symm ▸ runB)⟩

def finiteOne (s : Cpu) := execute OneSite.finiteZ.code s

def finiteCopied (s : Cpu) := execute outputCopy (finiteOne s)

def finiteReturned (s : Cpu) := execute (ReturnLane true) (finiteCopied s)

structure FinishAccess (base : Val) (rights : Authority) (s : Cpu) : Prop where
  literal : (copiedRegion (base + BitVec.ofNat 64 x86OneDelta) 6).Valid
  z : (copiedRegion (s.regs.get .rsp + 96#64) 6).Valid
  notLiteral : (copiedRegion (s.regs.get .rsp + 96#64) 6).Disjoint
    (copiedRegion (base + BitVec.ofNat 64 x86OneDelta) 6)
  stack : (copyRegion (s.regs.get .rsp) 18).Valid
  output : (copyRegion (s.regs.get .rbp) 18).Valid
  apart : (copyRegion (s.regs.get .rsp) 18).Disjoint (copyRegion (s.regs.get .rbp) 18)
  oneGrants : DataGrants rights OneSite.finiteZ.code s
  copyGrants : DataGrants rights outputCopy (finiteOne s)
  ret : canonical ((finiteCopied s).mem.readSize .q ((finiteCopied s).regs.get .rsp + 216#64 + 48#64)) = true
  retRead : ∀ i ≤ 6, ∀ p, DataByte
    ⟨false, s.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p → canonical p = true ∧ rights.readable p

theorem finite_finish_paired (fast : Bool) {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x295#64) (pcB : b.rip = base + 0x295#64)
    (imageA : loaded (profileWrapperBytes fast) base a) (imageB : loaded (profileWrapperBytes fast) base b)
    (codeA : CodeAuthority (profileWrapperBytes fast) base rightsA)
    (codeB : CodeAuthority (profileWrapperBytes fast) base rightsB)
    (liveA : a.ms = none) (liveB : b.ms = none)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp) (sameOutput : a.regs.get .rbp = b.regs.get .rbp)
    (grantsA : FinishAccess base rightsA a) (grantsB : FinishAccess base rightsB b) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (finiteReturned a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (finiteReturned b) := by
  obtain ⟨front, runA, runB⟩ := profile_one_paired fast .finiteZ a b pcA pcB imageA imageB codeA codeB liveA liveB
    sameStack sameOutput grantsA.oneGrants grantsB.oneGrants
  obtain ⟨spA, outA, aliveA, nextA⟩ := one_replay_frame .finiteZ base a liveA pcA
  obtain ⟨spB, outB, aliveB, nextB⟩ := one_replay_frame .finiteZ base b liveB pcB
  change (finiteOne a).regs.get .rsp = _ at spA
  change (finiteOne b).regs.get .rsp = _ at spB
  change (finiteOne a).regs.get .rbp = _ at outA
  change (finiteOne b).regs.get .rbp = _ at outB
  change (finiteOne a).rip = _ at nextA
  change (finiteOne b).rip = _ at nextB
  have copyA : (finiteOne a).rip = base + 0x2cf#64 := by
    rw [nextA, pcA, BitVec.add_assoc]; rfl
  have copyB : (finiteOne b).rip = base + 0x2cf#64 := by
    rw [nextB, pcB, BitVec.add_assoc]; rfl
  have stack : (finiteOne a).regs.get .rsp = (finiteOne b).regs.get .rsp :=
    spA.trans (sameStack.trans spB.symm)
  have output : (finiteOne a).regs.get .rbp = (finiteOne b).regs.get .rbp :=
    outA.trans (sameOutput.trans outB.symm)
  have codeA' := runA.keeps_code ⟨codeA.code, codeA.separate⟩ imageA
  have codeB' := runB.keeps_code ⟨codeB.code, codeB.separate⟩ imageB
  obtain ⟨mid, writeA, writeB, copiedA, copiedB⟩ := profile_output_copy_paired fast (finiteOne a) (finiteOne b)
    copyA copyB codeA' codeB' codeA codeB aliveA aliveB stack output
    (by rw [spA]; exact grantsA.stack) (by rw [spB]; exact grantsB.stack)
    (by rw [outA]; exact grantsA.output) (by rw [outB]; exact grantsB.output)
    (by rw [spA, outA]; exact grantsA.apart) (by rw [spB, outB]; exact grantsB.apart) grantsA.copyGrants grantsB.copyGrants
  have retA : (finiteCopied a).rip = base + BitVec.ofNat 64 (returnOffset true) := by
    rw [show (finiteCopied a).rip = _ from copiedA.pc, copyA, BitVec.add_assoc]; rfl
  have retB : (finiteCopied b).rip = base + BitVec.ofNat 64 (returnOffset true) := by
    rw [show (finiteCopied b).rip = _ from copiedB.pc, copyB, BitVec.add_assoc]; rfl
  have finalA : (finiteCopied a).regs.get .rsp = a.regs.get .rsp := copiedA.stack.trans spA
  have finalB : (finiteCopied b).regs.get .rsp = b.regs.get .rsp := copiedB.stack.trans spB
  obtain ⟨back, finishA, finishB⟩ := profile_return_paired fast true (finiteCopied a) (finiteCopied b) retA retB
    (writeA.keeps_code ⟨codeA.code, codeA.separate⟩ codeA') (writeB.keeps_code ⟨codeB.code, codeB.separate⟩ codeB')
    codeA codeB copiedA.live copiedB.live grantsA.ret grantsB.ret
    (finalA.trans (sameStack.trans finalB.symm))
    (return_grants rightsA true (finiteCopied a) copiedA.live (by rw [finalA]; exact grantsA.retRead))
    (return_grants rightsB true (finiteCopied b) copiedB.live (by rw [finalB]; exact grantsB.retRead))
  exact ⟨front ++ (mid ++ back), runA.append (writeA.append finishA), runB.append (writeB.append finishB)⟩

end Crypto.BlsG1Uncompress.X86_64
