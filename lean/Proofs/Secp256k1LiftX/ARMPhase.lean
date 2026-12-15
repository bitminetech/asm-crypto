import Proofs.Secp256k1LiftX.ARMParityPath
import Proofs.Secp256k1LiftX.Stages

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Linked (LinkedExecution)
open Arm64 (Instr)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length decodedEvents_append)
open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags)
open Crypto.P256.ModPow.ARM64 (PublicFlow fixedRegisters operations checkedFlow paired_flow)
open Crypto.ARM64.Imported (instructionObservation)

def phaseCode : Phase → List Instr
  | .root => compareOutput ++ [compareResult]
  | .init one => initCode one
  | .copy y => copyCode y
  | .parity => parityCode
  | .success => [successStatus]

def phaseOffset : Phase → Nat
  | .root => 252
  | .init one => initOffset one
  | .copy y => copyOffset y
  | .parity => 372
  | .success => 440

def phaseTrace (part : Phase) (u : State) := decodedEvents (phaseCode part) u

structure PhaseAt (base : BitVec 64) (s : State) (part : Phase) (next : Nat) (u : State) : Prop where
  regs : Registers base s u
  pc : u.pc = base + BitVec.ofNat 64 (phaseOffset part)
  after : (runDecoded (phaseCode part) u).pc = base + BitVec.ofNat 64 next
  live : (runDecoded (phaseCode part) u).status = .Running
  stack : (runDecoded (phaseCode part) u).sp = u.sp

theorem PhaseAt.common {base : BitVec 64} {s t u v : State} {part next}
    (a : PhaseAt base s part next u) (b : PhaseAt base t part next v)
    (same : work s = work t) : SameSite u v :=
  ⟨a.pc.trans b.pc.symm,
    a.regs.stack.trans ((congrArg (fun d => d.locals.base) same).trans b.regs.stack.symm),
    a.regs.output.trans ((congrArg (fun d => d.point.base) same).trans b.regs.output.symm),
    a.regs.pool.trans b.regs.pool.symm,a.regs.live,b.regs.live⟩

private def fragment : Phase → PublicFlow
  | .root => fixedRegisters [15] (compareOutput.take 5) ++ fixedRegisters [] (compareOutput.drop 5)
  | .init b => fixedRegisters [13] (initCode b)
  | .copy y => fixedRegisters [13,19] ((copyCode y).take 1) ++ fixedRegisters [13,14] ((copyCode y).drop 1)
  | .parity => fixedRegisters [] parityRead
  | .success => fixedRegisters [] [successStatus]

private def finish : Phase → List Instr
  | .root => [compareResult]
  | .parity => [parityJump]
  | _ => []

private theorem shape (part : Phase) :
    phaseCode part = operations (fragment part) ++ finish part ∧
    checkedFlow [19,28] (fragment part) = true ∧ needsFlags (operations (fragment part)) = false := by
  cases part with
  | init b | copy b => cases b <;> decide +kernel
  | _ => decide +kernel

private theorem final_live (part : Phase) (u : State)
    (live : (runDecoded (finish part) u).status = .Running) : u.status = .Running := by
  cases part with
  | root => change (runDecoded [compareResult] u).status = _ at live
            rw [compare_result_effect] at live
            exact live
  | parity =>
    change (if (u.readReg64 .x9).getLsbD 0 == false then u.setPC (u.pc + 36#64) else u.advancePC).status = _ at live
    split at live <;> exact live
  | _ => exact live

private theorem final_public (part : Phase) (u v : State) (pc : u.pc = v.pc) (sp : u.sp = v.sp)
    (out : (runDecoded (finish part) u).pc = (runDecoded (finish part) v).pc)
    (stack : (runDecoded (finish part) u).sp = (runDecoded (finish part) v).sp) :
    decodedEvents (finish part) u = decodedEvents (finish part) v := by
  have branch (i : Instr) (data : ∀ s, Crypto.ARM64.Imported.dataAccesses i s = [])
      (endPC : (runDecoded [i] u).pc = (runDecoded [i] v).pc)
      (endSP : (runDecoded [i] u).sp = (runDecoded [i] v).sp) :
      decodedEvents [i] u = decodedEvents [i] v := by
    change [instructionObservation i u] = [instructionObservation i v]
    change (Arm64.execInstWithSvc Arm64.noSyscalls i u).pc = (Arm64.execInstWithSvc Arm64.noSyscalls i v).pc at endPC
    change (Arm64.execInstWithSvc Arm64.noSyscalls i u).sp = (Arm64.execInstWithSvc Arm64.noSyscalls i v).sp at endSP
    simp only [instructionObservation,pc,sp,data,endPC,endSP]
  cases part with
  | root => exact branch compareResult (fun _ => rfl) out stack
  | parity => exact branch parityJump (fun _ => rfl) out stack
  | _ => rfl

theorem PhaseAt.public_trace {base : BitVec 64} {s t u v : State} {part next}
    (a : PhaseAt base s part next u) (b : PhaseAt base t part next v)
    (same : work s = work t) : phaseTrace part u = phaseTrace part v := by
  have eq := a.common b same
  have publicRegs : PublicRegisters [19,28] u v := by
    refine ⟨eq.pc,eq.stack,?_⟩
    intro r h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl
    · exact eq.output
    · exact eq.pool
  obtain ⟨ops,verified,flags⟩ := shape part
  have liveA := a.live
  have liveB := b.live
  have pc := a.after.trans b.after.symm
  have sp := a.stack.trans (eq.stack.trans b.stack.symm)
  simp only [ops,Crypto.Poly1305.ARM64.run_append] at liveA liveB pc sp
  obtain ⟨events,after⟩ := paired_flow (fragment part) publicRegs
    (fun h => by rw [flags] at h; contradiction) verified (final_live part _ liveA) (final_live part _ liveB)
  rw [phaseTrace,phaseTrace,ops,decodedEvents_append,decodedEvents_append,events,
    final_public part _ _ after.pc after.stack pc sp]

end Crypto.Secp256k1.LiftX.ARM64
