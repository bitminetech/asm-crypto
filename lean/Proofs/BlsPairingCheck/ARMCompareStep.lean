import Proofs.BlsPairingCheck.ARMCompareStart

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Arm64.State}
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Arm64 (Instr)
open Crypto.ARM64.Imported (instructionObservation dataAccesses addWithCarry64_sub)
open Arm64

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)

structure Compared (l : Layout) (i n k : Nat) (s t : Arm64.State) : Prop where
  fixed : Preserved s t
  same : memory t = memory s
  ptrs : Pointers l i n k t
  pc : t.pc = s.pc + 24#64
  left : t.readReg64 .x13 = s.readReg64 .x13 + 16#64
  right : t.readReg64 .x14 = s.readReg64 .x14 + 16#64
  result : t.readReg64 .x15 = (s.readReg64 .x15 ||| ((memory s).read64 (s.readReg64 .x13) ^^^ (memory s).read64 (s.readReg64 .x14)) ||| ((memory s).read64 (s.readReg64 .x13 + 8#64) ^^^ (memory s).read64 (s.readReg64 .x14 + 8#64)))

theorem compare_step (p : Pointers l i n k s) (a : s.mem.canRead (s.readReg64 .x13) 8 = true)
    (b : s.mem.canRead (s.readReg64 .x13 + 8#64) 8 = true)
    (c : s.mem.canRead (s.readReg64 .x14) 8 = true)
    (d : s.mem.canRead (s.readReg64 .x14 + 8#64) 8 = true) :
    Compared l i n k s (runDecoded comparePair s) := by
  obtain ⟨work,output,remn,cur,num⟩ := p
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at work output remn cur num a b c d
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [comparePair,runDecoded,execInstWithSvc,execLdp,evalAddrMode,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,execLogicalShift,evalLogical,
    Memory.readSized,shiftVal,shift64,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
    State.advancePC,RegFile.read,RegFile.write,a,b,c,d,work,output,remn,cur,num,BitVec.add_assoc,
    memory,BlsMillerLoop.ARM64.memory]

theorem Comparing.next (h : Comparing l a j s) (e : Compared l i n k s t)
    : Comparing l a (j+2) t := by
  constructor
  · rw [e.left,h.left]
    rw [show 16#64 = 8#64 + 8#64 from rfl,← BitVec.add_assoc,word_next,word_next]
  · rw [e.right,h.right]
    rw [show 16#64 = 8#64 + 8#64 from rfl,← BitVec.add_assoc,word_next,word_next]
  · rw [e.result,h.value,h.left,h.right,e.same,word_next,word_next]
    rfl

#print axioms compare_step
#print axioms Comparing.next

end Crypto.BlsPairingCheck.ARM64
