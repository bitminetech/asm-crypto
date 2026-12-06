import Proofs.Ed25519PublicKey.ARM64CallerReturnTrace
import Proofs.Ed25519PublicKey.ARM64LinkedMemoryFrame
import Proofs.Ed25519PublicKey.ARM64PublicKeyABI
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public checkPublicFragment needsFlags)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (decodeAt checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.Reference.SHA512Block (Word)

private theorem localLinked {code : List Arm64.Instr}
    (forms : code.all Crypto.Poly1305.ARM64.localInstruction = true) :
    code.all linkedInstruction = true := by
  apply List.all_eq_true.mpr
  intro i h
  simp [linkedInstruction, List.all_eq_true.mp forms i h]

private theorem registerFragment_tracePublic {base : Word} {s t : Arm64.State} {off : Nat}
    {code : List Arm64.Instr}
    (checked : checkStraightLine publicKeyProgram off code = true)
    (pub : checkPublicFragment [] code = true) (flags : needsFlags code = false)
    (pcS : s.pc = base + BitVec.ofNat 64 off) (pcT : t.pc = base + BitVec.ofNat 64 off)
    (textS : (publicKeyProgram base).CodeLoaded s.mem) (textT : (publicKeyProgram base).CodeLoaded t.mem)
    (liveS : (runDecoded code s).status = .Running) (liveT : (runDecoded code t).status = .Running)
    (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (runDecoded code s) ∧ LinkedReplay t es (runDecoded code t) ∧
      (runDecoded code s).sp = (runDecoded code t).sp ∧ es.length = code.length := by
  obtain ⟨es, a⟩ := fragment_replay checked pcS textS liveS
  obtain ⟨_, b⟩ := fragment_replay checked pcT textT liveT
  have same : PublicRegisters [] s t := ⟨pcS.trans pcT.symm, sp, by simp⟩
  have observed := replay_public a b same (by rw [flags]; intro no; contradiction) pub
  have forms := localLinked (checkStraightLine_permitted checked)
  exact ⟨es, LinkedReplay.from a forms, observed.1.symm ▸ LinkedReplay.from b forms, observed.2.stack,
    by rw [a.decoded_events, Crypto.HMACSHA256.ARM64.decodedEvents_length]⟩

private theorem branchEvents (delta : Word) {s t : Arm64.State}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    [instructionObservation (.bl delta) s] = [instructionObservation (.bl delta) t] := by
  change ([⟨s.pc, s.pc + delta, s.sp, s.sp, []⟩] : List InstructionObservation) =
    [⟨t.pc, t.pc + delta, t.sp, t.sp, []⟩]
  rw [pc, sp]

theorem publicKey_callArgumentsTrace_count {base : Word} {s t : Arm64.State}
    {off callOff : Nat} {delta : Word} {code : List Arm64.Instr} (fits : callOff < 2^64)
    (checked : checkStraightLine publicKeyProgram off code = true)
    (pub : checkPublicFragment [] code = true) (flags : needsFlags code = false)
    (call : decodeAt publicKeyProgram callOff = some (.bl delta))
    (pcS : s.pc = base + BitVec.ofNat 64 off) (pcT : t.pc = base + BitVec.ofNat 64 off)
    (siteS : (runDecoded code s).pc = base + BitVec.ofNat 64 callOff)
    (siteT : (runDecoded code t).pc = base + BitVec.ofNat 64 callOff)
    (textS : (publicKeyProgram base).CodeLoaded s.mem) (textT : (publicKeyProgram base).CodeLoaded t.mem)
    (liveS : (runDecoded code s).status = .Running) (liveT : (runDecoded code t).status = .Running)
    (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (linkedBranch (runDecoded code s) delta) ∧
      LinkedReplay t es (linkedBranch (runDecoded code t) delta) ∧ es.length = code.length + 1 := by
  obtain ⟨_, a, b, siteSP, argsCount⟩ := registerFragment_tracePublic checked pub flags pcS pcT textS textT liveS liveT sp
  have branchS := linkedBranch_replays Ed25519PublicKeyImage.ARM64.public_key base (runDecoded code s)
    callOff delta fits call siteS (a.keepsCode textS) liveS
  have branchT := linkedBranch_replays Ed25519PublicKeyImage.ARM64.public_key base (runDecoded code t)
    callOff delta fits call siteT (b.keepsCode textT) liveT
  have forms : [Arm64.Instr.bl delta].all linkedInstruction = true := by simp [linkedInstruction, linkedControl]
  have same := branchEvents delta (siteS.trans siteT.symm) siteSP
  exact ⟨_, a.append (LinkedReplay.from branchS forms), b.append (same.symm ▸ LinkedReplay.from branchT forms), by simp only [List.length_append, argsCount, List.length_cons, List.length_nil]⟩

theorem publicKey_finishTrace_count {base : Word} {s t u v : Arm64.State}
    (a : PublicKeySavedFrame s (runDecoded publicKeyStatusCode u))
    (b : PublicKeySavedFrame t (runDecoded publicKeyStatusCode v))
    (pcS : u.pc = base + 76#64) (pcT : v.pc = base + 76#64)
    (retS : (runDecoded publicKeyStatusCode u).pc = base + 80#64)
    (retT : (runDecoded publicKeyStatusCode v).pc = base + 80#64)
    (textS : (publicKeyProgram base).CodeLoaded u.mem) (textT : (publicKeyProgram base).CodeLoaded v.mem)
    (liveS : (runDecoded publicKeyStatusCode u).status = .Running)
    (liveT : (runDecoded publicKeyStatusCode v).status = .Running)
    (doneS : (runDecoded publicKeyRestore (runDecoded publicKeyStatusCode u)).status = .Running)
    (doneT : (runDecoded publicKeyRestore (runDecoded publicKeyStatusCode v)).status = .Running)
    (sp : s.sp = t.sp) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ es, LinkedReplay u es (runDecoded publicKeyRestore (runDecoded publicKeyStatusCode u)) ∧
      LinkedReplay v es (runDecoded publicKeyRestore (runDecoded publicKeyStatusCode v)) ∧ es.length ≤ 32 := by
  have stack := a.stack.trans ((congrArg (· - 288#64) sp).trans b.stack.symm)
  have beforeSP : u.sp = v.sp := stack
  obtain ⟨_, zeroS, zeroT, _, zeroCount⟩ := registerFragment_tracePublic publicKey_decodes.2.2.2.2.2.2.2.1
    (by decide +kernel) (by decide +kernel) pcS pcT textS textT liveS liveT beforeSP
  have checked := publicKey_decodes.2.2.2.2.2.2.2.2
  obtain ⟨_, aNative⟩ := fragment_replay checked retS (zeroS.keepsCode textS) doneS
  obtain ⟨_, bNative⟩ := fragment_replay checked retT (zeroT.keepsCode textT) doneT
  have sameReturn := (a.slots ⟨1, by decide⟩).trans (lr.trans (b.slots ⟨1, by decide⟩).symm)
  have same := aNative.decoded_events.trans
    ((callerLeave_tracePublic 192 (retS.trans retT.symm) stack a.aligned b.aligned a.readable b.readable sameReturn).trans
      bNative.decoded_events.symm)
  have forms := localLinked (checkStraightLine_permitted checked)
  exact ⟨_, zeroS.append (LinkedReplay.from aNative forms), zeroT.append (same.symm ▸ LinkedReplay.from bNative forms),
    by simp only [List.length_append, zeroCount, aNative.decoded_events,
      Crypto.HMACSHA256.ARM64.decodedEvents_length]; decide +kernel⟩

set_option maxRecDepth 8192 in
theorem publicKey_callArgumentsTrace {base : Word} {s t : Arm64.State}
    {off callOff : Nat} {delta : Word} {code : List Arm64.Instr} (fits : callOff < 2^64)
    (checked : checkStraightLine publicKeyProgram off code = true)
    (pub : checkPublicFragment [] code = true) (flags : needsFlags code = false)
    (call : decodeAt publicKeyProgram callOff = some (.bl delta))
    (pcS : s.pc = base + BitVec.ofNat 64 off) (pcT : t.pc = base + BitVec.ofNat 64 off)
    (siteS : (runDecoded code s).pc = base + BitVec.ofNat 64 callOff)
    (siteT : (runDecoded code t).pc = base + BitVec.ofNat 64 callOff)
    (textS : (publicKeyProgram base).CodeLoaded s.mem) (textT : (publicKeyProgram base).CodeLoaded t.mem)
    (liveS : (runDecoded code s).status = .Running) (liveT : (runDecoded code t).status = .Running)
    (sp : s.sp = t.sp) :
    ∃ es, LinkedReplay s es (linkedBranch (runDecoded code s) delta) ∧
      LinkedReplay t es (linkedBranch (runDecoded code t) delta) := by
  obtain ⟨es, a', b', _⟩ := publicKey_callArgumentsTrace_count fits checked pub flags call pcS pcT siteS siteT textS textT liveS liveT sp
  exact ⟨es, a', b'⟩

set_option maxRecDepth 8192 in
theorem publicKey_finishTrace {base : Word} {s t u v : Arm64.State}
    (a : PublicKeySavedFrame s (runDecoded publicKeyStatusCode u))
    (b : PublicKeySavedFrame t (runDecoded publicKeyStatusCode v))
    (pcS : u.pc = base + 76#64) (pcT : v.pc = base + 76#64)
    (retS : (runDecoded publicKeyStatusCode u).pc = base + 80#64)
    (retT : (runDecoded publicKeyStatusCode v).pc = base + 80#64)
    (textS : (publicKeyProgram base).CodeLoaded u.mem) (textT : (publicKeyProgram base).CodeLoaded v.mem)
    (liveS : (runDecoded publicKeyStatusCode u).status = .Running)
    (liveT : (runDecoded publicKeyStatusCode v).status = .Running)
    (doneS : (runDecoded publicKeyRestore (runDecoded publicKeyStatusCode u)).status = .Running)
    (doneT : (runDecoded publicKeyRestore (runDecoded publicKeyStatusCode v)).status = .Running)
    (sp : s.sp = t.sp) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ es, LinkedReplay u es (runDecoded publicKeyRestore (runDecoded publicKeyStatusCode u)) ∧
      LinkedReplay v es (runDecoded publicKeyRestore (runDecoded publicKeyStatusCode v)) := by
  obtain ⟨es, a', b', _⟩ := publicKey_finishTrace_count a b pcS pcT retS retT textS textT liveS liveT doneS doneT sp lr
  exact ⟨es, a', b'⟩

end Crypto.Ed25519.PublicKey.ARM64
