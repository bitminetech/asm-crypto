import Proofs.Ed25519PublicKey.ARM64ReboundRootReturn
import Proofs.Ed25519PublicKey.ARM64CallerReturnTrace

namespace Crypto.Ed25519.PublicKey.ARM64.Rebound

open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.Reference.SHA512Block (Word)

private theorem sameStatusEvents {a b : Arm64.State} (pc : a.pc = b.pc) (sp : a.sp = b.sp) :
    decodedEvents publicKeyStatusCode a = decodedEvents publicKeyStatusCode b := by
  change ([⟨a.pc, a.pc + 4#64, a.sp, a.sp, []⟩] : List InstructionObservation) = _
  rw [pc, sp]
  rfl

private theorem markingControl (s : Arm64.State) :
    (markPublicKeyResult s).pc = s.pc + 4#64 ∧ (markPublicKeyResult s).sp = s.sp := ⟨rfl, rfl⟩

def reboundRootReturned (s : Arm64.State) : Arm64.State :=
  runDecoded publicKeyRestore (markPublicKeyResult s)

theorem reboundEpilogue_matched {base : Word} {s t a b : Arm64.State}
    (entryS : RootOpenMemory base s) (entryT : RootOpenMemory base t)
    (codeS : (publicKeyProgram base).CodeLoaded a.mem) (codeT : (publicKeyProgram base).CodeLoaded b.mem)
    (pcS : a.pc = base + 76#64) (pcT : b.pc = base + 76#64)
    (aliveS : a.status = .Running) (aliveT : b.status = .Running)
    (frameS : PublicKeySavedFrame s (markPublicKeyResult a))
    (frameT : PublicKeySavedFrame t (markPublicKeyResult b))
    (sp : s.sp = t.sp) (link : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ trace, LinkedReplay a trace (reboundRootReturned a) ∧ LinkedReplay b trace (reboundRootReturned b) ∧
      PublicKeyABI s (reboundRootReturned a) ∧ PublicKeyABI t (reboundRootReturned b) ∧
      (reboundRootReturned a).mem = a.mem ∧ (reboundRootReturned b).mem = b.mem ∧ trace.length ≤ 16 := by
  have outS := reboundRootReturn entryS codeS pcS aliveS frameS
  have outT := reboundRootReturn entryT codeT pcT aliveT frameT
  have pc := pcS.trans pcT.symm
  have markedPC := (markingControl a).1.trans ((congrArg (· + 4#64) pc).trans (markingControl b).1.symm)
  have markedSP := frameS.stack.trans ((congrArg (· - 288#64) sp).trans frameT.stack.symm)
  have actualSP := (markingControl a).2.symm.trans (markedSP.trans (markingControl b).2)
  have address := (frameS.slots ⟨1, by decide⟩).trans (link.trans (frameT.slots ⟨1, by decide⟩).symm)
  have returned := callerLeave_tracePublic 192#12 markedPC markedSP frameS.aligned frameT.aligned
    frameS.readable frameT.readable address
  have observed := congrArg₂ List.append (sameStatusEvents pc actualSP) returned
  have pathT := Eq.mpr (congrArg (fun es => LinkedReplay b es (reboundRootReturned b)) observed) outT.1
  exact ⟨_, outS.1, pathT, outS.2.1, outT.2.1, outS.2.2, outT.2.2, by
    simp only [List.length_append, decodedEvents_length]
    decide +kernel⟩

end Crypto.Ed25519.PublicKey.ARM64.Rebound
