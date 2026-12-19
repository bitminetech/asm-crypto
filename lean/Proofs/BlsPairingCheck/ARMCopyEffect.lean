import Proofs.BlsPairingCheck.ARMCopyReplay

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

open Crypto.BlsFp12Conjugate (copyWords)
variable {j : Nat}

structure CopiedWord (l : Layout) (base : Word) (i n k j : Nat) (s t : Arm64.State) : Prop where
  fixed : Preserved s t
  wrote : memory t = BlsPairingCheck.transfer l (memory s) j
  ptrs : Pointers l i n k t
  pc : t.pc = base + BitVec.ofNat 64 (copyAt (j+1))
  idx : Index l (j+1) t
  seen : copyEvents s = BlsFp12CyclotomicPow.ARM64.moveEvents s.pc s.sp l.temp l.work
    (BitVec.ofNat 64 (8*j)) (j+1 == 72)

theorem Cursor.move_word (h : Cursor start l 488 i n k s) (idx : Index l j s) (hj : j < 72) :
    CopiedWord l start.pc i n k j s (runDecoded wordCode s) := by
  have grants := h.copy_rights idx hj
  obtain ⟨_,_,_,pc,mem,ix,keep,src,work,out,left,cur,num,events⟩ :=
    one_move s ⟨j,hj⟩ idx.idx grants.1 grants.2
  have p := h.ptrs
  rw [p.work,idx.fromTemp,idx.idx] at mem events
  refine ⟨keep,mem,⟨work.trans p.work,out.trans p.output,left.trans p.remaining,
    cur.trans p.current,num.trans p.count⟩,?_,⟨ix,src.trans idx.fromTemp⟩,events⟩
  change (runDecoded [BlsFp12CyclotomicPow.ARM64.again] (runDecoded copyBody s)).pc = _
  rw [pc,h.pc]
  by_cases last : j+1 = 72 <;> simp only [copyAt,last,if_true,if_false,BitVec.add_assoc]
  rfl

#print axioms Cursor.move_word

end Crypto.BlsPairingCheck.ARM64
