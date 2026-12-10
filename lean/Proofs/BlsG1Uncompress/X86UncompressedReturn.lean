import Proofs.BlsG1Uncompress.X86HeaderDispatch
import Proofs.BlsG1Uncompress.X86ReturnReplay

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)

def afterCompressedTest (s : Cpu) : Cpu :=
  execute [HeaderTest.compressed.check, HeaderTest.compressed.branch] (step readHeader s)

theorem compressed_test_return {base : Val} (s : Cpu)
    (pc : s.rip = base + 0x17#64)
    (read : HeaderRead s (step readHeader s))
    (route : HeaderRoute (step readHeader s) (afterCompressedTest s) .compressed)
    (plain : s.mem.readSize .b (s.regs.get .rbx) &&& 128#64 = 0#64) :
    (afterCompressedTest s).rip = base + BitVec.ofNat 64 (returnOffset false) ∧
    (afterCompressedTest s).regs.get .rsp = s.regs.get .rsp ∧
    (afterCompressedTest s).mem = s.mem := by
  have taken : HeaderTest.compressed.taken ((step readHeader s).regs.get .r12) = true := by
    rw [read.header, HeaderTest.taken, BitVec.and_assoc,
      show 255#64 &&& 128#64 = 128#64 by decide, plain]
    rfl
  have control := route.pc
  rw [taken, read.pc, pc] at control
  refine ⟨?_, ?_, route.memory.trans read.memory⟩
  · simpa only [if_true, HeaderTest.displacement, BitVec.add_assoc,
      show 0x17#64 + (4#64 + (13#64 + 0x3c2#64)) = BitVec.ofNat 64 (returnOffset false) by decide]
      using control
  · rw [route.registers, read.registers]
    simp [Regs.get_set_ne]

theorem paired_uncompressed_return {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0x17#64) (pcB : b.rip = base + 0x17#64)
    (imageA : loaded x86Instructions base a) (imageB : loaded x86Instructions base b)
    (entryA : CodeAuthority x86Instructions base rightsA) (entryB : CodeAuthority x86Instructions base rightsB)
    (aliveA : a.ms = none) (aliveB : b.ms = none)
    (sameInput : a.regs.get .rbx = b.regs.get .rbx)
    (sameByte : a.mem.readSize .b (a.regs.get .rbx) = b.mem.readSize .b (b.regs.get .rbx))
    (plain : a.mem.readSize .b (a.regs.get .rbx) &&& 128#64 = 0#64)
    (readA : canonical (a.regs.get .rbx) = true ∧ rightsA.readable (a.regs.get .rbx))
    (readB : canonical (b.regs.get .rbx) = true ∧ rightsB.readable (b.regs.get .rbx))
    (target : canonical (base + 0x3ea#64) = true)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp)
    (retA : canonical (a.mem.readSize .q (a.regs.get .rsp + 216#64 + 48#64)) = true)
    (retB : canonical (b.mem.readSize .q (b.regs.get .rsp + 216#64 + 48#64)) = true)
    (readableA : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
      ⟨false, a.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ rightsA.readable p)
    (readableB : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
      ⟨false, b.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ rightsB.readable p) :
    let a' := execute (ReturnLane false) (afterCompressedTest a)
    let b' := execute (ReturnLane false) (afterCompressedTest b)
    ∃ events, LinkedReplay (wrapperFamily base) rightsA a events a' ∧
      LinkedReplay (wrapperFamily base) rightsB b events b' ∧
      a'.regs.get .rax = 10#64 ∧ b'.regs.get .rax = 10#64 ∧ a'.mem = a.mem ∧ b'.mem = b.mem := by
  obtain ⟨front, startA, startB, headA, headB, routeA, routeB, _⟩ :=
    paired_load_and_compressed_test a b pcA pcB imageA imageB entryA entryB
      aliveA aliveB sameInput sameByte readA readB target
  obtain ⟨pcA', spA', memA'⟩ := compressed_test_return a pcA headA routeA plain
  obtain ⟨pcB', spB', memB'⟩ := compressed_test_return b pcB headB routeB (sameByte ▸ plain)
  have targetA : canonical ((afterCompressedTest a).mem.readSize .q
      ((afterCompressedTest a).regs.get .rsp + 216#64 + 48#64)) = true := by
    rw [spA', memA']; exact retA
  have targetB : canonical ((afterCompressedTest b).mem.readSize .q
      ((afterCompressedTest b).regs.get .rsp + 216#64 + 48#64)) = true := by
    rw [spB', memB']; exact retB
  have loadedA : loaded x86Instructions base (afterCompressedTest a) := by
    intro j h
    change UInt8.ofBitVec ((afterCompressedTest a).mem.read _) = _
    rw [memA']; exact imageA j h
  have loadedB : loaded x86Instructions base (afterCompressedTest b) := by
    intro j h
    change UInt8.ofBitVec ((afterCompressedTest b).mem.read _) = _
    rw [memB']; exact imageB j h
  obtain ⟨tail, finishA, finishB⟩ := paired_return_linked false
    (afterCompressedTest a) (afterCompressedTest b) pcA' pcB' loadedA loadedB entryA entryB
    routeA.live routeB.live targetA targetB (spA'.trans (sameStack.trans spB'.symm))
    (return_grants rightsA false _ routeA.live (by simpa only [spA'] using readableA))
    (return_grants rightsB false _ routeB.live (by simpa only [spB'] using readableB))
  have resultA := return_effect false _ routeA.live targetA
  have resultB := return_effect false _ routeB.live targetB
  exact ⟨front ++ tail, startA.append finishA, startB.append finishB,
    resultA.1, resultB.1, resultA.2.2.2.1.trans memA', resultB.2.2.2.1.trans memB'⟩

end Crypto.BlsG1Uncompress.X86_64
