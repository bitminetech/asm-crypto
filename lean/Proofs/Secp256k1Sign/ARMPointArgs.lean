import Proofs.Secp256k1Sign.ARMBlocks
import Proofs.Secp256k1Sign.ARMArgs

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.Secp256k1.PointDouble.ARM64 (move)

open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)

set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

def pointArgs (mul : Bool) : List Instr :=
  if mul then
    [addImm .x19 .sp 776,addImm .x2 .sp 616,addImm .x1 .sp 488,addImm .x0 .sp 520]
  else [addImm .x0 .sp 616,addImm .x1 .sp 712]

def pointSite (mul : Bool) : Fin 16 := if mul then 5 else 6

def pointOffset (mul : Bool) : Nat := if mul then 876 else 896
def pointFirst (mul : Bool) : Nat := if mul then 219 else 224

theorem point_bytes (os) : ∀ mul : Bool,
    span os (pointFirst mul) (pointArgs mul).length = pointArgs mul ∧
    (pointOffset mul,pointFirst mul,(pointArgs mul).length) ∈ blocks := by
  cases os <;> decide +kernel

structure PointPrepared (mul : Bool) (s t : State) : Prop where
  first : t.readReg64 .x0 = s.sp + if mul then 520#64 else 616#64
  second : t.readReg64 .x1 = s.sp + if mul then 488#64 else 712#64
  product : mul = true → t.readReg64 .x2 = s.sp + 616#64
  rptr : t.readReg64 .x19 = if mul then s.sp + 776#64 else s.readReg64 .x19
  pc : t.pc = s.pc + if mul then 16#64 else 8#64
  memory : t.mem = s.mem
  live : t.status = s.status
  stack : t.sp = s.sp
  saved : ∀ r : BitVec 5, 4#5 ≤ r → r ≠ 19#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

theorem point_effect_args (mul : Bool) (s : State) :
    PointPrepared mul s (runDecoded (pointArgs mul) s) := by
  cases mul <;> constructor
  all_goals try
    intro r hr h19
    have h0 : r ≠ 0#5 := by bv_omega
    have h1 : r ≠ 1#5 := by bv_omega
    have h2 : r ≠ 2#5 := by bv_omega
    have h3 : r ≠ 3#5 := by bv_omega
  all_goals simp (config := {decide := true}) [pointArgs,runDecoded,addImm,execInstWithSvc,
    execAddSubImm,evalAddSub,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
    State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc,addWithCarry64_add, *]

theorem point_args_public (mul : Bool) {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (pointArgs mul) s = decodedEvents (pointArgs mul) t := by
  cases mul
  all_goals simp (config := {decide := true}) [pointArgs,decodedEvents,instructionObservation,dataAccesses,addImm,execInstWithSvc,
    execAddSubImm,evalAddSub,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.advancePC,RegFile.write,BitVec.add_assoc,pc,sp]

theorem point_args_replay (mul : Bool) {os base s} (pc : s.pc = base + BitVec.ofNat 64 (pointOffset mul))
    (code : (program os base ()).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (program os base) s (decodedEvents (pointArgs mul) s)
      (runDecoded (pointArgs mul) s) := by
  have h := block_checked os (point_bytes os mul).2 (point_bytes os mul).1
  obtain ⟨_,path⟩ := fragment_replay h pc code ((point_effect_args _ s).live.trans live)
  rw [← path.decoded_events]
  exact replay_linked (imageAt := program os base) (routine := ()) path (checkStraightLine_permitted h)

end Crypto.Secp256k1.Sign.ARM64
