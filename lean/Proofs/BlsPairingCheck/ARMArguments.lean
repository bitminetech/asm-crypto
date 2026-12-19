import Proofs.BlsPairingCheck.ARMPorts
import Proofs.BlsPairingCheck.ARMCode
import Proofs.BlsMillerLoop.ARMCarry

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop.ARM64 (Prepared Carried)

structure Pointers (l : Layout) (i n k : Nat) (s : Arm64.State) : Prop where
  work : s.readReg64 .x20 = l.work
  output : s.readReg64 .x21 = l.valid
  remaining : s.readReg64 .x22 = BitVec.ofNat 64 n
  current : s.readReg64 .x23 = l.current i
  count : s.readReg64 .x24 = BitVec.ofNat 64 k

variable {s t : Arm64.State} {l : Layout} {i n k : Nat} {len : Word}

theorem Pointers.carry (h : Pointers l i n k s) (r : Carried s t) :
    Pointers l i n k t :=
  ⟨r.x20.trans h.work,
   r.x21.trans h.output,
   r.x22.trans h.remaining,
   r.x23.trans h.current,
   r.x24.trans h.count⟩

theorem prepare_g1 (current : s.readReg64 .x23 = l.current i) (slot : s.readReg64 .x25 = l.row k) :
    let t := runDecoded g1Args s
    BlsMillerLoop.ARM64.Prepared s t 8#64 ∧ G1Args l i k t := by
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [g1Args,runDecoded,addImm,
    Arm64.execInstWithSvc,Arm64.evalAddSub,addWithCarry64_add,Arm64.State.readReg,Arm64.State.readReg64,
    Arm64.State.writeReg,Arm64.State.writeReg64,Arm64.State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,← current,← slot,BitVec.add_assoc]

theorem prepare_conj (work : s.readReg64 .x20 = l.work) :
    let t := runDecoded conjArgs s
    BlsMillerLoop.ARM64.Prepared s t 8#64 ∧ ConjArgs l t := by
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [conjArgs,runDecoded,addImm,
    Arm64.execInstWithSvc,Arm64.evalAddSub,addWithCarry64_add,Arm64.State.readReg,Arm64.State.readReg64,
    Arm64.State.writeReg,Arm64.State.writeReg64,Arm64.State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,Layout.temp,Layout.queue,← work,BitVec.add_assoc]

theorem prepare_miller (work : s.readReg64 .x20 = l.work) (count : s.readReg64 .x24 = BitVec.ofNat 64 k) :
    let t := runDecoded millerArgs s
    BlsMillerLoop.ARM64.Prepared s t 16#64 ∧ MillerArgs l k t := by
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [millerArgs,conjArgs,runDecoded,addImm,move,
    Arm64.execInstWithSvc,Arm64.evalAddSub,addWithCarry64_add,Arm64.State.readReg,Arm64.State.readReg64,
    Arm64.State.writeReg,Arm64.State.writeReg64,Arm64.State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,
    Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,Layout.temp,Layout.queue,← work,Layout.pool,← count,BitVec.add_assoc]

theorem prepare_mul (work : s.readReg64 .x20 = l.work) :
    let t := runDecoded mulArgs s
    BlsMillerLoop.ARM64.Prepared s t 12#64 ∧ MulArgs l t := by
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [mulArgs,runDecoded,addImm,
    Arm64.execInstWithSvc,Arm64.evalAddSub,addWithCarry64_add,Arm64.State.readReg,Arm64.State.readReg64,
    Arm64.State.writeReg,Arm64.State.writeReg64,Arm64.State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,Layout.temp,Layout.queue,← work,BitVec.add_assoc]

#print axioms Pointers.carry
#print axioms prepare_g1
#print axioms prepare_conj
#print axioms prepare_miller
#print axioms prepare_mul

end Crypto.BlsPairingCheck.ARM64
