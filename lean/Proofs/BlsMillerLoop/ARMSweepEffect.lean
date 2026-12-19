import Proofs.BlsMillerLoop.ARMSweepPath

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (instructionObservation)
open Arm64 (ConditionHolds)

def Sweep.next (phase : Sweep) (i n : Nat) :=
  if i+1 < n then phase.repeatAt else phase.leaveAt

theorem Sweep.effect (phase : Sweep) {s : Arm64.State} {b : Buffers} {i : Nat} {base : Word}
    (v : b.Valid) (hi : i < b.count)
    (pos : s.pc = base + BitVec.ofNat 64 phase.bumpAt)
    (row : s.readReg64 .x25 = b.row i) (left : s.readReg64 .x26 = BitVec.ofNat 64 (b.count - i)) :
    let t := runDecoded bump s
    phase.advance s = {t with pc := base + BitVec.ofNat 64 (phase.next i b.count)} := by
  let t := runDecoded bump s
  have flag : ConditionHolds .NE t.pstate = true ↔ i+1 < b.count :=
    (next_row v hi row left).2.2
  obtain ⟨_,_,_,atPC,_⟩ := bumped s
  have here : t.pc = base + BitVec.ofNat 64 phase.branchAt := by
    unfold t
    rw [atPC,pos,BitVec.add_assoc,phase.positions.1]
  have fall : t.pc + 4#64 = base + BitVec.ofNat 64 phase.leaveAt := by
    rw [here,BitVec.add_assoc,phase.positions.2.1]
  have back : t.pc + (-BitVec.ofNat 64 phase.distance) =
      base + BitVec.ofNat 64 phase.repeatAt := by
    rw [here,BitVec.add_assoc,phase.positions.2.2]
  change execute (phase.jump) t = {t with pc := _}
  change (if ConditionHolds .NE t.pstate then t.setPC (t.pc + (-BitVec.ofNat 64 phase.distance))
    else t.advancePC) = _
  by_cases more : i+1 < b.count
  · rw [if_pos (flag.mpr more),back,Sweep.next,if_pos more]
    rfl
  · rw [if_neg (mt flag.mp more),Sweep.next,if_neg more,← fall]
    rfl

#print axioms Sweep.effect

end Crypto.BlsMillerLoop.ARM64
