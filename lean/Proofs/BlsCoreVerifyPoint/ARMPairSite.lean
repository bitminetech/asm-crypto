import Proofs.BlsCoreVerifyPoint.SamePacket
import Proofs.BlsPairingCheck.ARMSerial
import Proofs.BlsCoreVerifyPoint.ARMGenerator

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

open Crypto.BlsG1Neg.ARM64 (WordGrants pairEventsSeries)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}

open Crypto.BlsPairingCheck (Pair)
open Crypto.BlsPairingCheck.ARM64 (buffers SamePublic)

variable {xs : List Pair}

structure PairInput (l : Layout) (msg : Input l.hash l.msg) (base : Address)
    (a s : State) (xs : List Pair) : Prop where
  arrived : Arrived l msg base a s .pair
  data : BlsCoreVerifyPoint.Ready l (memory s) (BlsG1Double.readPoint (memory a) l.point) (wire l (memory a))
  packetEq : packet l (memory s) = xs

theorem Published.arrive (p : Entry l msg dst base a) (h : Published l msg base a s) :
    PairInput l msg base a (entered .pair s) (packet l (memory s)) := by
  obtain ⟨z,work,_⟩ := h.progress.arrive p .pair
  obtain ⟨value,eq⟩ := h.data.keep p.inputs.space.layout work
  exact ⟨z,value,eq⟩

theorem PairInput.buffers_eq (h : PairInput l msg base a s xs) : buffers s = l.check := by
  have args := h.arrived.landing.actual
  have two := h.data.count
  unfold buffers
  rw [args.1,args.2.1,args.2.2]
  change BlsPairingCheck.Layout.mk _ _ _ ((memory s).read64 l.work.base).toNat = _
  rw [two]
  rfl

theorem PairInput.input (h : PairInput l msg base a s xs) : BlsPairingCheck.Input l.check (memory s) xs := by
  rw [← h.packetEq]
  exact h.data.input

theorem PairInput.same (h : PairInput l msg base a s xs) (j : PairInput l msg base b t xs)
    (same : (a.sp) = (b.sp)) : SamePublic s t := by
  have left := h.arrived.landing
  have right := j.arrived.landing
  have eq : stack a = stack b := by simp only [stack,same]
  exact ⟨left.pc.trans right.pc.symm,left.sp.trans ((congrArg Stack.child eq).trans right.sp.symm),
    left.link.trans right.link.symm,h.buffers_eq.trans j.buffers_eq.symm⟩

theorem PairInput.stack_eq (h : PairInput l msg base a s xs) :
    (Crypto.BlsPairingCheck.ARM64.stack s).full = Crypto.HMACSHA256.stackRegion (stack a).child 3856 := by
  unfold Crypto.BlsPairingCheck.ARM64.stack
  rw [h.arrived.landing.sp]
  rfl

#print axioms Published.arrive
#print axioms PairInput.buffers_eq
#print axioms PairInput.input
#print axioms PairInput.same
#print axioms PairInput.stack_eq

end Crypto.BlsCoreVerifyPoint.ARM64.Stages
