import Proofs.BlsG1Uncompress.X86InvalidTailReturn
import Proofs.BlsG1Uncompress.X86CaptureFrame

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (savedBase)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
theorem paired_invalid_entry_return {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = base + 0#64) (pcB : b.rip = base + 0#64)
    (imageA : loaded x86Instructions base a) (imageB : loaded x86Instructions base b)
    (entryA : CodeAuthority x86Instructions base rightsA) (entryB : CodeAuthority x86Instructions base rightsB)
    (aliveA : a.ms = none) (aliveB : b.ms = none)
    (sameInput : a.regs.get .rdi = b.regs.get .rdi)
    (headerA : (a.mem.readSize .b (a.regs.get .rdi)) &&& 255#64 = 192#64)
    (headerB : (b.mem.readSize .b (b.regs.get .rdi)) &&& 255#64 = 192#64)
    (sameByte : a.mem.readSize .b (a.regs.get .rdi) = b.mem.readSize .b (b.regs.get .rdi))
    (inputA : ∀ j < 48, canonical (a.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
      rightsA.readable (a.regs.get .rdi + BitVec.ofNat 64 j))
    (inputB : ∀ j < 48, canonical (b.regs.get .rdi + BitVec.ofNat 64 j) = true ∧
      rightsB.readable (b.regs.get .rdi + BitVec.ofNat 64 j))
    (outsideA : ∀ j < 48, 48 ≤ (a.regs.get .rdi + BitVec.ofNat 64 j - savedBase a).toNat)
    (outsideB : ∀ j < 48, 48 ≤ (b.regs.get .rdi + BitVec.ofNat 64 j - savedBase b).toNat)
    (badTail : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
      (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView a.mem) (a.regs.get .rdi))) 1 ≠ true)
    (sameTail : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
      (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView a.mem) (a.regs.get .rdi))) 1 =
      EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
      (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView b.mem) (b.regs.get .rdi))) 1)
    (invalidTarget : canonical (base + 0x3ea#64) = true)
    (finiteTarget : canonical (base + 0x117#64) = true)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp)
    (writeA : ∀ i < 6, ∀ p, Crypto.X86_64.DataByte
      ⟨true, a.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)), 8⟩ p → canonical p = true ∧ rightsA.writable p)
    (writeB : ∀ i < 6, ∀ p, Crypto.X86_64.DataByte
      ⟨true, b.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)), 8⟩ p → canonical p = true ∧ rightsB.writable p)
    (returnA : canonical (a.mem.readSize .q (a.regs.get .rsp)) = true)
    (returnB : canonical (b.mem.readSize .q (b.regs.get .rsp)) = true)
    (returnOutsideA : ∀ j < 8, 48 ≤ (a.regs.get .rsp + BitVec.ofNat 64 j - savedBase a).toNat)
    (returnOutsideB : ∀ j < 8, 48 ≤ (b.regs.get .rsp + BitVec.ofNat 64 j - savedBase b).toNat)
    (readA : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
      ⟨false, a.regs.get .rsp - 264#64 + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p → canonical p = true ∧ rightsA.readable p)
    (readB : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
      ⟨false, b.regs.get .rsp - 264#64 + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p → canonical p = true ∧ rightsB.readable p) :
    let a' := execute capture a
    let b' := execute capture b
    let ah := step readHeader a'
    let bh := step readHeader b'
    let x := HeaderTest.compressed
    let y := HeaderTest.infinity
    let z := HeaderTest.infinityHeader
    let a3 := execute [z.check, z.branch] (execute [y.check, y.branch] (execute [x.check, x.branch] ah))
    let b3 := execute [z.check, z.branch] (execute [y.check, y.branch] (execute [x.check, x.branch] bh))
    ∃ events, LinkedReplay (wrapperFamily base) rightsA a events
      (execute (ReturnLane false) (execute tailDecision (execute tailScan a3))) ∧
      LinkedReplay (wrapperFamily base) rightsB b events
      (execute (ReturnLane false) (execute tailDecision (execute tailScan b3))) ∧
      (execute (ReturnLane false) (execute tailDecision (execute tailScan a3))).regs.get .rax = 10#64 ∧
      (execute (ReturnLane false) (execute tailDecision (execute tailScan b3))).regs.get .rax = 10#64 ∧
      (execute (ReturnLane false) (execute tailDecision (execute tailScan a3))).mem = Crypto.HMACSHA256.X86_64.pushedMemory a 6 ∧
      (execute (ReturnLane false) (execute tailDecision (execute tailScan b3))).mem = Crypto.HMACSHA256.X86_64.pushedMemory b 6 := by
  let a' := execute capture a
  let b' := execute capture b
  obtain ⟨prefixEvents, runA, runB, ca, cb, ia, ib⟩ := paired_capture_linked a b pcA pcB imageA imageB
    entryA entryB aliveA aliveB sameStack (capture_grants rightsA a aliveA writeA) (capture_grants rightsB b aliveB writeB)
  have nextA : a'.rip = base + 0x17#64 := by rw [ca.pc, pcA]; simp [BitVec.add_assoc]
  have nextB : b'.rip = base + 0x17#64 := by rw [cb.pc, pcB]; simp [BitVec.add_assoc]
  have bytesA := capture_input_bytes a aliveA (a.regs.get .rdi) outsideA
  have bytesB := capture_input_bytes b aliveB (b.regs.get .rdi) outsideB
  have byteA : a'.mem.readSize .b (a.regs.get .rdi) = a.mem.readSize .b (a.regs.get .rdi) := by
    simpa [Mem.readSize, Size.bytes] using capture_read_size a aliveA (a.regs.get .rdi) 1 (by
      intro j hj; exact outsideA j (by omega))
  have byteB : b'.mem.readSize .b (b.regs.get .rdi) = b.mem.readSize .b (b.regs.get .rdi) := by
    simpa [Mem.readSize, Size.bytes] using capture_read_size b aliveB (b.regs.get .rdi) 1 (by
      intro j hj; exact outsideB j (by omega))
  have wordA : a'.mem.readSize .q (a.regs.get .rsp) = a.mem.readSize .q (a.regs.get .rsp) := by
    simpa [Mem.readSize, Size.bytes] using capture_read_size a aliveA (a.regs.get .rsp) 8 returnOutsideA
  have wordB : b'.mem.readSize .q (b.regs.get .rsp) = b.mem.readSize .q (b.regs.get .rsp) := by
    simpa [Mem.readSize, Size.bytes] using capture_read_size b aliveB (b.regs.get .rsp) 8 returnOutsideB
  have addrA : a'.regs.get .rsp + 216#64 + 48#64 = a.regs.get .rsp := by rw [ca.stack]; bv_omega
  have addrB : b'.regs.get .rsp + 216#64 + 48#64 = b.regs.get .rsp := by rw [cb.stack]; bv_omega
  have headA : (a'.mem.readSize .b (a'.regs.get .rbx)) &&& 255#64 = 192#64 := by rw [ca.input, byteA]; exact headerA
  have headB : (b'.mem.readSize .b (b'.regs.get .rbx)) &&& 255#64 = 192#64 := by rw [cb.input, byteB]; exact headerB
  have sameHead : a'.mem.readSize .b (a'.regs.get .rbx) = b'.mem.readSize .b (b'.regs.get .rbx) := by
    rw [ca.input, cb.input, byteA, byteB]; exact sameByte
  have sameIn : a'.regs.get .rbx = b'.regs.get .rbx := by rw [ca.input, cb.input, sameInput]
  have inA : ∀ j < 48, canonical (a'.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
      rightsA.readable (a'.regs.get .rbx + BitVec.ofNat 64 j) := by rw [ca.input]; exact inputA
  have inB : ∀ j < 48, canonical (b'.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
      rightsB.readable (b'.regs.get .rbx + BitVec.ofNat 64 j) := by rw [cb.input]; exact inputB
  have bad : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
      (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView a'.mem) (a'.regs.get .rbx))) 1 ≠ true := by
    rw [ca.input, bytesA]; exact badTail
  have tails : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
      (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView a'.mem) (a'.regs.get .rbx))) 1 =
      EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
      (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView b'.mem) (b'.regs.get .rbx))) 1 := by
    rw [ca.input, cb.input, bytesA, bytesB]; exact sameTail
  have stack : a'.regs.get .rsp = b'.regs.get .rsp := by rw [ca.stack, cb.stack, sameStack]
  have retA : canonical (a'.mem.readSize .q (a'.regs.get .rsp + 216#64 + 48#64)) = true := by
    rw [addrA, wordA]; exact returnA
  have retB : canonical (b'.mem.readSize .q (b'.regs.get .rsp + 216#64 + 48#64)) = true := by
    rw [addrB, wordB]; exact returnB
  have readableA : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
      ⟨false, a'.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ rightsA.readable p := by rw [ca.stack]; exact readA
  have readableB : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
      ⟨false, b'.regs.get .rsp + 216#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
      canonical p = true ∧ rightsB.readable p := by rw [cb.stack]; exact readB
  obtain ⟨endEvents, endA, endB, statusA, statusB, endMemA, endMemB⟩ := paired_invalid_load_return a' b' nextA nextB ia ib entryA entryB
    ca.live cb.live sameIn headA headB sameHead inA inB bad tails invalidTarget finiteTarget stack retA retB readableA readableB
  exact ⟨prefixEvents ++ endEvents, runA.append endA, runB.append endB, statusA, statusB, endMemA.trans ca.memory, endMemB.trans cb.memory⟩

end Crypto.BlsG1Uncompress.X86_64
