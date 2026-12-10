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
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (execute site.code b) ∧ events.length = site.code.length := by
  obtain ⟨eventsA, runA⟩ := wrapper_replay_image (one_profile_checked fast site) pcA imageA codeA grantsA
    (one_replay_frame site base a liveA pcA).2.2.1
  obtain ⟨eventsB, runB⟩ := wrapper_replay_image (one_profile_checked fast site) pcB imageB codeB grantsB
    (one_replay_frame site base b liveB pcB).2.2.1
  have matched : eventsA = eventsB := by
    rw [replay_observes runA, replay_observes runB,
      one_observations_public site base a b pcA pcB liveA liveB sameStack sameOutput]
  exact ⟨eventsA, profile_wrapper_linked runA, profile_wrapper_linked (matched.symm ▸ runB), by rw [replay_observes runA, wrapper_observations_length]⟩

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
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (finiteReturned b) ∧
      ∃ copyEvents, LinkedReplay (profileWrapperFamily fast base) rightsA a copyEvents (finiteCopied a) ∧
        LinkedReplay (profileWrapperFamily fast base) rightsB b copyEvents (finiteCopied b) ∧ events.length ≤ 100 := by
  obtain ⟨front, runA, runB, oneCount⟩ := profile_one_paired fast .finiteZ a b pcA pcB imageA imageB codeA codeB liveA liveB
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
  obtain ⟨mid, writeA, writeB, copiedA, copiedB, copyCount⟩ := profile_output_copy_paired fast (finiteOne a) (finiteOne b)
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
  obtain ⟨back, finishA, finishB, returnCount⟩ := profile_return_paired fast true (finiteCopied a) (finiteCopied b) retA retB
    (writeA.keeps_code ⟨codeA.code, codeA.separate⟩ codeA') (writeB.keeps_code ⟨codeB.code, codeB.separate⟩ codeB')
    codeA codeB copiedA.live copiedB.live grantsA.ret grantsB.ret
    (finalA.trans (sameStack.trans finalB.symm))
    (return_grants rightsA true (finiteCopied a) copiedA.live (by rw [finalA]; exact grantsA.retRead))
    (return_grants rightsB true (finiteCopied b) copiedB.live (by rw [finalB]; exact grantsB.retRead))
  exact ⟨front ++ (mid ++ back), runA.append (writeA.append finishA), runB.append (writeB.append finishB),
    front ++ mid, runA.append writeA, runB.append writeB, by
    simp only [List.length_append, oneCount, copyCount, returnCount]
    decide +kernel⟩

theorem finite_finish_result {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 0x295#64) (live : s.ms = none)
    (access : FinishAccess base rights s) :
    let out := finiteReturned s
    out.regs.get .rax = 0#64 ∧
    out.regs.get .rsp = s.regs.get .rsp + 216#64 + 48#64 + 8#64 ∧
    out.rip = (finiteCopied s).mem.readSize .q (s.regs.get .rsp + 216#64 + 48#64) ∧
    (readWords (byteView out.mem) (s.regs.get .rbp)).bytes =
      (readWords (byteView s.mem) (s.regs.get .rsp)).bytes ∧
    (readWords (byteView out.mem) (s.regs.get .rbp + 48#64)).bytes =
      (readWords (byteView s.mem) (s.regs.get .rsp + 48#64)).bytes ∧
    (readWords (byteView out.mem) (s.regs.get .rbp + 96#64)).bytes =
      (readWords (byteView s.mem) (base + BitVec.ofNat 64 x86OneDelta)).bytes := by
  obtain ⟨sp, rbp, alive, _⟩ := one_replay_frame .finiteZ base s live pc
  change (finiteOne s).regs.get .rsp = _ at sp
  change (finiteOne s).regs.get .rbp = _ at rbp
  have stack : (copyRegion ((finiteOne s).regs.get .rsp) 18).Valid := by rw [sp]; exact access.stack
  have output : (copyRegion ((finiteOne s).regs.get .rbp) 18).Valid := by rw [rbp]; exact access.output
  have apart : (copyRegion ((finiteOne s).regs.get .rsp) 18).Disjoint
      (copyRegion ((finiteOne s).regs.get .rbp) 18) := by rw [sp, rbp]; exact access.apart
  have copied := copy_output (finiteOne s) alive stack output apart
  have returnSP : (finiteCopied s).regs.get .rsp = s.regs.get .rsp := copied.stack.trans sp
  obtain ⟨status, returnedSP, returnedPC, mem, _⟩ :=
    return_effect true (finiteCopied s) copied.live access.ret
  obtain coord := output_coordinate (finiteOne s) alive stack output apart
  simp only [sp, rbp] at coord
  have upper : (s.regs.get .rsp).toNat + 144 ≤ 2^64 := access.stack
  have add48 : (s.regs.get .rsp + 48#64).toNat = (s.regs.get .rsp).toNat + 48 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  have add96 : (s.regs.get .rsp + 96#64).toNat = (s.regs.get .rsp).toNat + 96 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
  have keep (p : Val) (valid : (Region.mk p 48).Valid)
      (away : ∀ q, (Region.mk p 48).Contains q → ¬(copiedRegion (s.regs.get .rsp + 96#64) 6).Contains q) :
      readWords (byteView (finiteOne s).mem) p = readWords (byteView s.mem) p := by
    apply Crypto.BlsFp12Conjugate.words_agree _ _ valid
    intro q hit
    exact stored_one_outside .finiteZ base s live pc access.literal access.z access.notLiteral q (away q hit)
  have x := keep (s.regs.get .rsp) (by simp only [Region.Valid]; omega)
    (by simp only [Region.Contains, copiedRegion, add96]; intros; omega)
  have y := keep (s.regs.get .rsp + 48#64) (by simp only [Region.Valid, add48]; omega)
    (by simp only [Region.Contains, copiedRegion, add48, add96]; intros; omega)
  have z := stored_one_bytes .finiteZ base s live pc access.literal access.z access.notLiteral
  change (finiteReturned s).mem = _ at mem
  rw [returnSP] at returnedSP returnedPC
  refine ⟨status, returnedSP, returnedPC, ?_, ?_, ?_⟩
  · rw [mem]
    exact (show _ = (readWords (byteView (finiteOne s).mem) (s.regs.get .rsp)).bytes from by simpa using coord 0).trans
      (congrArg Crypto.BlsFpNeg.Words.bytes x)
  · rw [mem]
    exact (show _ = (readWords (byteView (finiteOne s).mem) (s.regs.get .rsp + 48#64)).bytes from coord 1).trans
      (congrArg Crypto.BlsFpNeg.Words.bytes y)
  · rw [mem]
    exact (coord 2).trans z

end Crypto.BlsG1Uncompress.X86_64
