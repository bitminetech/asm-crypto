import Proofs.Ed25519PublicKey.ARM64FieldImages
import Proofs.Ed25519PublicKey.ARM64ExpandReplay

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey.RISCV64 (PointCall PointOperation additionCalls doublingCalls)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine decodeAt)
open Crypto.ARM64.Imported (runDecoded instructionObservation address_delta loaded_fetch_of_fetch)
open Crypto.Reference.SHA512Block (Word)

def pointCallList : PointOperation → List PointCall
  | .addition => additionCalls
  | .doubling => doublingCalls

def callAt (op : PointOperation) (i : Fin (pointCallList op).length) := (pointCallList op).get i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem pointCall_exact (op : PointOperation) :
    ∀ i : Fin (pointCallList op).length,
      checkStraightLine (pointProgram op) (callSite op i.val - 12) (pointArgs (callAt op i)) = true ∧
      decodeAt (pointProgram op) (callSite op i.val) = some (fieldBranch op i.val (callAt op i)) := by
  cases op <;> decide +kernel

def fieldCallSiteCpu (op : PointOperation) (i : Fin (pointCallList op).length) (s : Arm64.State) :=
  runDecoded (pointArgs (callAt op i)) s

def fieldCalled (op : PointOperation) (i : Fin (pointCallList op).length) (s : Arm64.State) :=
  runDecoded [fieldBranch op i.val (callAt op i)] (fieldCallSiteCpu op i s)

def fieldCallReturned (op : PointOperation) (i : Fin (pointCallList op).length) (s : Arm64.State) :=
  runDecoded (fieldOperations (callAt op i).operation) (fieldCalled op i s)

private theorem linkedBranch_effect (s : Arm64.State) (disp : Word) :
    let entered := runDecoded [.bl disp] s
    entered.pc = s.pc + disp ∧ entered.readReg64 .lr = s.pc + 4#64 ∧
      entered.mem = s.mem ∧ entered.status = s.status := by
  simp (config := {decide := true}) [runDecoded, Arm64.execInstWithSvc, Arm64.State.writeReg64,
    Arm64.State.readReg64, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

structure PointCallAccess (op : PointOperation) (i : Fin (pointCallList op).length) (base : Word) (s : Arm64.State) : Prop where
  here : s.pc = base + BitVec.ofNat 64 (callSite op i.val - 12)
  site : (fieldCallSiteCpu op i s).pc = base + BitVec.ofNat 64 (callSite op i.val)
  running : (fieldCallSiteCpu op i s).status = .Running
  pointText : (pointProgram op base).CodeLoaded s.mem
  calleeText : (fieldProgram (callAt op i).operation (base + BitVec.ofNat 64 (fieldTarget op (callAt op i).operation))).CodeLoaded (fieldCalled op i s).mem
  callee : FieldAccess (callAt op i).operation (fieldCalled op i s)

structure PointCallPath (op : PointOperation) (i : Fin (pointCallList op).length) (base : Word) (s : Arm64.State) : Prop where
  args : ∃ events, Replay (pointProgram op base) s (pointArgs (callAt op i)) events (fieldCallSiteCpu op i s)
  branch : Replay (pointProgram op base) (fieldCallSiteCpu op i s) [fieldBranch op i.val (callAt op i)]
    [instructionObservation (fieldBranch op i.val (callAt op i)) (fieldCallSiteCpu op i s)] (fieldCalled op i s)
  callee : ∃ events,
    Replay (fieldProgram (callAt op i).operation (base + BitVec.ofNat 64 (fieldTarget op (callAt op i).operation)))
      (fieldCalled op i s) (fieldOperations (callAt op i).operation) events (fieldCallReturned op i s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem pointCall_replays (op : PointOperation) (i : Fin (pointCallList op).length) (base : Word) (s : Arm64.State)
    (ready : PointCallAccess op i base s) : PointCallPath op i base s := by
  let site := fieldCallSiteCpu op i s
  let call := callAt op i
  let target := base + BitVec.ofNat 64 (fieldTarget op call.operation)
  have bytes := pointCall_exact op i
  obtain ⟨events, front⟩ := Crypto.Poly1305.ARM64.fragment_replay bytes.1 ready.here ready.pointText ready.running
  have kept := front.keeps_code (Crypto.Poly1305.ARM64.checkStraightLine_permitted bytes.1) ready.pointText
  have small : callSite op i.val < 2^64 := by
    have bound := i.isLt
    cases op
    · change i.val < 18 at bound
      simp [callSite]
      omega
    · change i.val < 14 at bound
      simp [callSite]
      omega
  have offset : (site.pc - base).toNat = callSite op i.val := by
    rw [show site.pc = _ from ready.site, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have fetch : (pointProgram op base).fetch site.pc = some (fieldBranch op i.val call) := by
    change ((pointProgram op base).readWordOff (site.pc - base).toNat).bind Arm64.decode = _
    rw [offset]
    exact bytes.2
  have linked := linkedBranch_effect site
    (BitVec.ofNat 64 (fieldTarget op call.operation) - BitVec.ofNat 64 (callSite op i.val))
  have live : (fieldCalled op i s).status = .Running := linked.2.2.2.trans ready.running
  have destination : (fieldCalled op i s).pc = target := by
    rw [show (fieldCalled op i s).pc = _ from linked.1, show site.pc = _ from ready.site, BitVec.add_assoc]
    congr 1
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have ran := field_replays call.operation target (fieldCalled op i s) ready.callee destination live ready.calleeText
  exact ⟨⟨events, front⟩, .step ready.running fetch (loaded_fetch_of_fetch kept fetch) (.nil _ live), ran⟩

end Crypto.Ed25519.PublicKey.ARM64
