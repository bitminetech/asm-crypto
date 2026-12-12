import Proofs.KzgRootsOfUnity.Qualified.ARMInvocation

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)

inductive Callee | convert | pow | mul

def Callee.offset : Callee → Nat
  | .convert => arm64FromU64Call
  | .pow => arm64PowerCall
  | .mul => arm64MultiplyCall

def Callee.destination : Callee → Word → Word
  | .convert => fromU64Base
  | .pow => powerBase
  | .mul => multiplyBase

def Callee.branch : Callee → Instr
  | .convert => fromU64Call
  | .pow => powerCall
  | .mul => multiplyCall

def Callee.enter (c : Callee) (s : State) : State := execute c.branch s

theorem Callee.enters (c : Callee) {base : Word} {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 c.offset) :
    (c.enter s).pc = c.destination base ∧
    (c.enter s).readReg64 .lr = base + BitVec.ofNat 64 (c.offset + 4) ∧
    (c.enter s).sp = s.sp ∧ (c.enter s).mem = s.mem ∧
    (c.enter s).status = s.status := by
  cases c <;>
    simp [enter, execute, branch, offset, destination, fromU64Base, powerBase, multiplyBase,
      fromU64Call, powerCall, multiplyCall, execInstWithSvc, State.advancePC, State.setPC,
      State.writeReg64, State.readReg64, State.writeReg, State.readReg, RegFile.write, RegFile.read,
      pc, BitVec.add_assoc, arm64FromU64Call, arm64PowerCall, arm64MultiplyCall,
      arm64FromU64Delta, arm64PowerDelta, arm64MultiplyDelta]

theorem Callee.path (c : Callee) {base : Word} {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 c.offset)
    (loaded : (imageAt base .roots).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation c.branch s] (c.enter s) := by
  have fits : c.offset < 2 ^ 64 := by cases c <;> decide +kernel
  have bytes : decodeAt image c.offset = some c.branch := by cases c <;> decide +kernel
  have operation : Crypto.ARM64.Linked.Operation c.branch := by cases c <;> exact .call _
  exact wrapper_step pc fits bytes loaded live operation ((c.enters pc).2.2.2.2.trans live)

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
