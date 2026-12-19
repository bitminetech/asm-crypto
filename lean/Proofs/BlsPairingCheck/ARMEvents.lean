import Proofs.BlsPairingCheck.ARMInvoke
import Proofs.BlsPairingCheck.ARMSelect

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned resume entered entered_saved call_link)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Imported (instructionObservation dataAccesses)

def Site.trace (k : Site) (s : Arm64.State) : List Crypto.ARM64.Imported.InstructionObservation :=
  decodedEvents k.args s ++ [instructionObservation k.branch (runDecoded k.args s)]

private theorem trace_length (args : List Arm64.Instr) (s : Arm64.State) :
    (decodedEvents args s).length = args.length := by
  induction args generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [decodedEvents,List.length_cons,ih]

theorem Site.limit (k : Site) (s : Arm64.State) : (k.trace s).length ≤ 7 := by
  rw [trace,List.length_append,List.length_singleton,trace_length]
  cases k <;> decide

set_option maxHeartbeats 620000 in
theorem Site.public (k : Site) {s t : Arm64.State} (pc : s.pc = t.pc)
    (sp : s.sp = t.sp) : k.trace s = k.trace t := by
  cases k <;> simp (config := {decide := true}) [trace,args,branch,g2Args,g1Args,conjArgs,millerArgs,
    mulArgs,move,addImm,call,decodedEvents,runDecoded,instructionObservation,dataAccesses,
    Arm64.execInstWithSvc,Arm64.execMoveWide,Arm64.execDataProc3,Arm64.evalAddSub,Arm64.execLogicalShift,Arm64.evalLogical,
    Arm64.State.readReg,Arm64.State.writeReg,Arm64.State.readReg64,Arm64.State.writeReg64,
    Arm64.State.advancePC,Arm64.State.setPC,pc,sp,BitVec.add_assoc]

theorem Site.target (k : Site) (base : Word) (s : Arm64.State) :
    (k.child base s).pc = base + BitVec.ofInt 64 k.delta := rfl

theorem Site.resume_at {s t : Arm64.State} {base : Word} (k : Site)
    (p : BlsMillerLoop.ARM64.Prepared s (runDecoded k.args s) (BitVec.ofNat 64 k.argBytes))
    (post : Returned (k.child base s) t) :
    Carried s t ∧ t.pc = base + BitVec.ofNat 64 (k.offset + 4) ∧
      t.sp = s.sp :=
  resume p post

def Site.linkValue (site : Site) (base : Word) := base + BitVec.ofNat 64 (site.offset + 4)

theorem Site.link (site : Site) (base : Word) (s : Arm64.State) :
    let u := site.child base s
    u.readReg64 .lr = site.linkValue base :=
  call_link base site.offset site.delta (runDecoded site.args s)

theorem Preserved.of_carried {s t : Arm64.State} (r : Carried s t)
    (sp : t.sp = s.sp) (live : t.status = s.status) :
    Preserved s t :=
  ⟨sp,live,r.x18,r.vregs,r.fpsr,r.tpidrEl0⟩

#print axioms Site.limit
#print axioms Site.public
#print axioms Site.target
#print axioms Site.resume_at
#print axioms Site.link
#print axioms Preserved.of_carried

end Crypto.BlsPairingCheck.ARM64
