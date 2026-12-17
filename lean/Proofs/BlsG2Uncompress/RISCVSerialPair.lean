import Proofs.BlsG2Uncompress.RISCVFinitePair

set_option maxRecDepth 24000
set_option maxHeartbeats 540000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


structure SerialStart (base : Addr) (s : CPU) extends FiniteStart base s where
  literal : OneLiteral base s
  layout : FiniteLayout base s

theorem HeaderResult.done (h : HeaderResult s t) (mem : CallerMemory s) : SerialDone s t :=
  ⟨h.toSerialResult, h.toSerialABI, h.fixed, fun bad => (h.at_entry mem bad).output⟩

theorem serial_paired (a : SerialStart base s) (b : SerialStart base t) (same : PairedInput s t) :
    PairedRuns base s t := by
  have reject (bad : HeaderRejected s) : PairedRuns base s t := by
    obtain ⟨_, _, _, n, p, q, x, y⟩ := header_rejected_paired a.pc b.pc same.flow same.bytes
      a.memory b.memory a.ready.image b.ready.image a.ready.grants b.ready.grants bad
    exact ⟨_, _, _, n.trans (by unfold instructionBound; omega), .header p, .header q,
      x.done a.memory, y.done b.memory⟩
  let head := s.mem.read8 (s.reg 10#5)
  by_cases compressed : head.zeroExtend 64 &&& 128#64 = 0#64
  · exact reject (.inl compressed)
  by_cases finite : head.zeroExtend 64 &&& 64#64 = 0#64
  · exact finite_paired a.toFiniteStart b.toFiniteStart a.layout b.layout same
      (by rw [caller_header]; exact (wire_compressed head).mp compressed)
      (by rw [caller_header]; exact (wire_finite head).mp finite)
  by_cases canonical : head.zeroExtend 64 = 192#64
  · have h : head = 0xc0#8 := by
      simpa using congrArg (fun z : BitVec 64 => z.setWidth 8) canonical
    by_cases tail : EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes (callerBytes s)) 1 = true
    · have answer := valid_infinity_reference (callerBytes s) ((caller_header s).trans
        (congrArg UInt8.ofBitVec h)) tail
      obtain ⟨_, _, _, n, p, q, x, y, l, r⟩ := infinity_paired a.pc b.pc same.flow same.bytes
        a.memory b.memory a.ready.image b.ready.image a.ready.grants b.ready.grants
        a.literal b.literal a.layout.output b.layout.output h tail
      exact ⟨_, _, _, n.trans (by unfold instructionBound; omega), .header p, .header q,
        ⟨x, l, p.fixed a.ready.image, fun bad => False.elim (Option.some_ne_none _ (answer.symm.trans bad))⟩,
        ⟨y, r, q.fixed b.ready.image, fun bad => False.elim (Option.some_ne_none _ (answer.symm.trans ((congrArg reference same.bytes).trans bad)))⟩⟩
    · exact reject (.inr (.inr ⟨h, tail⟩))
  · exact reject (.inr (.inl ⟨compressed, finite, canonical⟩))

#print axioms HeaderResult.done
#print axioms serial_paired

end Crypto.BlsG2Uncompress.RISCV64
