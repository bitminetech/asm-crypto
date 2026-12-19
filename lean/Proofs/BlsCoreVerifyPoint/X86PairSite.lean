import Proofs.BlsCoreVerifyPoint.SamePacket
import Proofs.BlsPairingCheck.X86Serial
import Proofs.BlsCoreVerifyPoint.X86Generator

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerifyPoint.X86_64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsCoreVerifyPoint.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.BlsSkToPk.X86_64 (WordGrants)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsSkToPk (Literals install)

variable {c : Chunk}

open Crypto.BlsPairingCheck (Pair)
open Crypto.BlsPairingCheck.X86_64 (buffers SamePublic)

variable {xs : List Pair}

structure PairInput (l : Layout) (msg : Input l.hash l.msg) (fast : Bool) (base : Val)
    (a s : Cpu) (xs : List Pair) : Prop where
  arrived : Arrived l msg fast base a s .pair
  data : BlsCoreVerifyPoint.Ready l (memory s) (BlsG1Double.readPoint (memory a) l.point) (wire l (memory a))
  packetEq : packet l (memory s) = xs

theorem Published.arrive (p : Entry l msg dst base fast auth a) (h : Published l msg base a s) :
    PairInput l msg fast base a (entered fast .pair s) (packet l (memory s)) := by
  obtain ⟨z,work,_⟩ := h.progress.arrive p .pair
  obtain ⟨value,eq⟩ := h.data.keep p.inputs.space.layout work
  exact ⟨z,value,eq⟩

theorem PairInput.buffers_eq (h : PairInput l msg fast base a s xs) : buffers s = l.check := by
  have args := h.arrived.landing.actual
  have two := h.data.count
  unfold buffers
  rw [args.1,args.2.1,args.2.2]
  change BlsPairingCheck.Layout.mk _ _ _ ((memory s).read64 l.work.base).toNat = _
  rw [two]
  rfl

theorem PairInput.input (h : PairInput l msg fast base a s xs) : BlsPairingCheck.Input l.check (memory s) xs := by
  rw [← h.packetEq]
  exact h.data.input

theorem PairInput.same (h : PairInput l msg fast base a s xs) (j : PairInput l msg fast base b t xs)
    (same : (a.regs.get .rsp) = (b.regs.get .rsp)) : SamePublic s t := by
  have left := h.arrived.landing
  have right := j.arrived.landing
  have eq : stack a = stack b := by simp only [stack,same]
  exact ⟨left.pc.trans right.pc.symm,left.sp.trans ((congrArg Stack.child eq).trans right.sp.symm),
    left.link.trans right.link.symm,h.buffers_eq.trans j.buffers_eq.symm⟩

theorem PairInput.stack_eq (h : PairInput l msg fast base a s xs) :
    (Crypto.BlsPairingCheck.X86_64.stack s).full = Crypto.HMACSHA256.stackRegion (stack a).child 3688 := by
  unfold Crypto.BlsPairingCheck.X86_64.stack
  rw [h.arrived.landing.sp]
  rfl

#print axioms Published.arrive
#print axioms PairInput.buffers_eq
#print axioms PairInput.input
#print axioms PairInput.same
#print axioms PairInput.stack_eq

end Crypto.BlsCoreVerifyPoint.X86_64.Stages
