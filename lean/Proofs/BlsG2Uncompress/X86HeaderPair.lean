import Proofs.BlsG2Uncompress.X86InfinityResult
import Proofs.BlsG2Uncompress.X86CaptureFrame

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}

def headerByte (s : Cpu) := (inputBytes s)[0].toBitVec

theorem header_byte (s : Cpu) : headerByte s = s.mem.read (s.regs.get .rbx) := by
  simp [headerByte, inputBytes, ARM64.readMemoryBytes, byteView_read]

theorem header_load_value (s : Cpu) (h : HeaderRead s t) :
    t.regs.get .r12 = (headerByte s).zeroExtend 64 := by
  have read (m : Mem) (p : Val) : m.readSize .b p = (m.read p).zeroExtend 64 := by
    simp [Mem.readSize, Size.bytes, Mem.readN, BitVec.zeroExtend]
  rw [h.header, read, header_byte]
  exact (show ∀ v : BitVec 8, v.zeroExtend 64 &&& 255#64 = v.zeroExtend 64 by decide +kernel) _

def HeaderTest.applyTo (test : HeaderTest) (s : Cpu) := execute [test.check, test.branch] s

def HeaderTest.target : HeaderTest → Nat
  | .compressed | .infinityHeader => 0x5c3
  | .infinity => 0x1b6

def HeaderTest.conditionMet (test : HeaderTest) (octet : BitVec 8) : Bool :=
  match test with
  | .compressed => !octet.getLsbD 7
  | .infinity => !octet.getLsbD 6
  | .infinityHeader => octet != 0xc0#8

theorem header_decision (test : HeaderTest) :
    ∀ octet : BitVec 8, test.taken (octet.zeroExtend 64) = test.conditionMet octet := by
  cases test <;> decide +kernel

theorem header_destination (test : HeaderTest) :
    BitVec.ofNat 64 test.offset + (13#64 + test.displacement) = BitVec.ofNat 64 test.target := by
  cases test <;> decide +kernel

structure HeaderState (fast : Bool) (base : Val) (off : Nat) (origin current : Cpu) : Prop where
  pointer : current.rip = base + BitVec.ofNat 64 off
  alive : current.ms = none
  registers : current.regs = origin.regs
  memory : current.mem = origin.mem
  loaded : Crypto.X86_64.FieldReplay.loaded (instructions fast) base current

structure HeaderPair (fast : Bool) (base : Val) (ra rb : Authority) (a b : Cpu) : Prop where
  cursor : StoreCursor fast base 0x1b a b
  ea : CodeAuthority (instructions fast) base ra
  eb : CodeAuthority (instructions fast) base rb
  invalid : X86.canonical (base + 0x5c3#64) = true
  finite : X86.canonical (base + 0x1b6#64) = true
  data : inputBytes a = inputBytes b
  headA : a.regs.get .r12 = (headerByte a).zeroExtend 64
  headB : b.regs.get .r12 = (headerByte b).zeroExtend 64

theorem HeaderPair.start (c : HeaderPair fast base ra rb a b) :
    HeaderState fast base 0x1b a a ∧ HeaderState fast base 0x1b b b :=
  ⟨⟨c.cursor.pcA, c.cursor.liveA, rfl, rfl, c.cursor.imageA⟩,
   ⟨c.cursor.pcB, c.cursor.liveB, rfl, rfl, c.cursor.imageB⟩⟩

theorem HeaderState.follow (test : HeaderTest) {taken : Bool}
    (h : HeaderState fast base test.offset a s)
    (route : HeaderRoute s t test) (decision : test.taken (s.regs.get .r12) = taken) :
    HeaderState fast base (if taken then test.target else test.offset + 13) a t := by
  refine ⟨?_, route.live, route.registers.trans h.registers, route.memory.trans h.memory, ?_⟩
  · rw [route.pc, decision, h.pointer, BitVec.add_assoc]
    cases taken
    · simp only [Bool.false_eq_true, if_false, BitVec.ofNat_add]
    · rw [if_pos rfl, if_pos rfl, header_destination]
  · intro j inside
    change UInt8.ofBitVec (t.mem.read _) = _
    rw [route.memory]
    exact h.loaded j inside

theorem HeaderPair.test (c : HeaderPair fast base ra rb a b) (test : HeaderTest)
    (ha : HeaderState fast base test.offset a s) (hb : HeaderState fast base test.offset b t)
    {taken : Bool} (choice : test.conditionMet (headerByte a) = taken) :
    let loc := if taken then test.target else test.offset + 13
    ∃ ev, LinkedReplay (profileWrapperFamily fast base) ra s ev (test.applyTo s) ∧
      LinkedReplay (profileWrapperFamily fast base) rb t ev (test.applyTo t) ∧
      ev.length = 2 ∧ HeaderState fast base loc a (test.applyTo s) ∧ HeaderState fast base loc b (test.applyTo t) := by
  have same : headerByte a = headerByte b := by rw [headerByte, headerByte, c.data]
  have equal : s.regs.get .r12 = t.regs.get .r12 := by
    rw [ha.registers, hb.registers, c.headA, c.headB, same]
  have target : X86.canonical (base + BitVec.ofNat 64 test.target) = true := by
    cases test
    · exact c.invalid
    · exact c.finite
    · exact c.invalid
  obtain ⟨ev, pa, pb, xa, xb, _, n⟩ := profile_paired_header_linked fast test s t ha.pointer hb.pointer
    ha.loaded hb.loaded c.ea c.eb ha.alive hb.alive equal
    (by rw [ha.pointer, BitVec.add_assoc, BitVec.add_assoc, header_destination]; exact target)
    (by rw [hb.pointer, BitVec.add_assoc, BitVec.add_assoc, header_destination]; exact target)
  have decision : test.taken (s.regs.get .r12) = taken := by
    rw [ha.registers, c.headA, header_decision, choice]
  exact ⟨ev, pa, pb, n, ha.follow test xa decision, hb.follow test xb (equal ▸ decision)⟩

#print axioms header_byte
#print axioms header_load_value
#print axioms header_decision
#print axioms header_destination
#print axioms HeaderPair.start
#print axioms HeaderState.follow
#print axioms HeaderPair.test

end Crypto.BlsG2Uncompress.X86_64
