import Proofs.Ed25519PublicKey.ARM64CallerEntryReplay
import Proofs.Ed25519PublicKey.ARM64MulEntryGrants
import Proofs.HMACSHA256.ARM64FrameTrace
import Proofs.ARM64.ImportedTraceRelation

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded sp_immediate_observation_eq)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append enteredState enter_code frameEnterEvents saveCode save_code_events)
open Crypto.Poly1305.ARM64 (callerEnter)
open Crypto.Reference.SHA512Block (Word)

theorem callerEnter_tracePublic (locals : BitVec 12) {s t : Arm64.State}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (alignedS : s.spAligned = true) (alignedT : t.spAligned = true)
    (frameS : (s.sp - 96#64) &&& 15#64 = 0#64) (frameT : (t.sp - 96#64) &&& 15#64 = 0#64)
    (writeS : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writeT : ∀ i : Fin 12, t.mem.canWrite (t.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents (callerEnter locals) s = decodedEvents (callerEnter locals) t := by
  let left := enteredState s 96#64
  let right := enteredState t 96#64
  have top : left.sp = right.sp := congrArg (· - 96#64) sp
  have site : left.pc = right.pc := congrArg (· + 28#64) pc
  have reserve := sp_immediate_observation_eq .SUB locals false left right site top
  have frame : frameEnterEvents s.pc s.sp 96#64 = frameEnterEvents t.pc t.sp 96#64 := by rw [pc, sp]
  have savedS := save_code_events s _ alignedS frameS writeS
  have savedT := save_code_events t _ alignedT frameT writeT
  have stateS : runDecoded (saveCode 96#64) s = left := enter_code s _ alignedS frameS writeS
  have stateT : runDecoded (saveCode 96#64) t = right := enter_code t _ alignedT frameT writeT
  simp only [callerEnter, decodedEvents_append, savedS, savedT, stateS, stateT, frame, decodedEvents]
  exact congrArg (fun e => frameEnterEvents t.pc t.sp 96#64 ++ [e]) reserve

private theorem expandArguments_trace {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents publicKeyExpandArgs s = decodedEvents publicKeyExpandArgs t := by
  change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64, s.pc + 4#64 + 4#64, s.sp, s.sp, []⟩,
    ⟨s.pc + 4#64 + 4#64, s.pc + 4#64 + 4#64 + 4#64, s.sp, s.sp, []⟩] : List InstructionObservation) =
    [⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩,
    ⟨t.pc + 4#64, t.pc + 4#64 + 4#64, t.sp, t.sp, []⟩,
    ⟨t.pc + 4#64 + 4#64, t.pc + 4#64 + 4#64 + 4#64, t.sp, t.sp, []⟩]
  rw [pc, sp]

private theorem call_trace (d : Word) {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    instructionObservation (.bl d) s = instructionObservation (.bl d) t := by
  change (⟨s.pc, s.pc + d, s.sp, s.sp, []⟩ : InstructionObservation) = ⟨t.pc, t.pc + d, t.sp, t.sp, []⟩
  rw [pc, sp]

set_option maxRecDepth 8192 in
theorem publicKeyEntry_tracePublic {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (alignedS : s.spAligned = true) (alignedT : t.spAligned = true)
    (frameS : (s.sp - 96#64) &&& 15#64 = 0#64) (frameT : (t.sp - 96#64) &&& 15#64 = 0#64)
    (writeS : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writeT : ∀ i : Fin 12, t.mem.canWrite (t.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    publicKeyEntryEvents s = publicKeyEntryEvents t := by
  have left := publicKeySaved_effect s alignedS frameS writeS
  have right := publicKeySaved_effect t alignedT frameT writeT
  have savePC := left.2.2.1.trans ((congrArg (· + 32#64) pc).trans right.2.2.1.symm)
  have saveSP := left.1.trans ((congrArg (· - 288#64) sp).trans right.1.symm)
  have argsPC (u : Arm64.State) : (runDecoded publicKeyExpandArgs u).pc = u.pc + 12#64 := by
    change u.pc + 4#64 + 4#64 + 4#64 = u.pc + 12#64
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have argsSP (u : Arm64.State) : (runDecoded publicKeyExpandArgs u).sp = u.sp := rfl
  have beforePC : (publicKeyExpandSite s).pc = (publicKeyExpandSite t).pc :=
    (argsPC (publicKeySaved s)).trans ((congrArg (· + 12#64) savePC).trans (argsPC (publicKeySaved t)).symm)
  have beforeSP : (publicKeyExpandSite s).sp = (publicKeyExpandSite t).sp :=
    (argsSP (publicKeySaved s)).trans (saveSP.trans (argsSP (publicKeySaved t)).symm)
  have save : decodedEvents publicKeySave s = decodedEvents publicKeySave t :=
    callerEnter_tracePublic 192 pc sp alignedS alignedT frameS frameT writeS writeT
  unfold publicKeyEntryEvents
  exact congrArg₂ List.append (congrArg₂ List.append save (expandArguments_trace savePC saveSP))
    (congrArg (fun e => [e]) (call_trace _ beforePC beforeSP))

structure PublicKeyEntryCall (windows : Bool) (base : Word) (s : Arm64.State) : Prop where
  entry : s.pc = base
  running : s.status = .Running
  code : (publicKeyProgram base).CodeLoaded s.mem
  aligned : s.spAligned = true
  available : 1504 ≤ s.sp.toNat
  read : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true
  stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false
  write : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p →
    ((s.mem.perm p).w && !(s.mem.perm p).x) = true

private theorem PublicKeyEntryCall.bottom {windows base s} (call : PublicKeyEntryCall windows base s) :
    (s.sp - 96#64) &&& 15#64 = 0#64 :=
  subAligned s.sp 96 (by have := call.available; omega) (by decide) (beq_iff_eq.mp call.aligned)

theorem publicKeyEntry_linkedTracePublic_count {windows base s t} (left : PublicKeyEntryCall windows base s)
    (right : PublicKeyEntryCall windows base t) (sameStack : s.sp = t.sp) :
    ∃ events, LinkedReplay s events (publicKeyExpandEntry s) ∧
      LinkedReplay t events (publicKeyExpandEntry t) ∧ events.length ≤ 32 := by
  have first := publicKey_linkedEntryEventsFromCaller left.entry left.running left.code left.aligned left.bottom
    left.available left.read left.stable left.write
  have second := publicKey_linkedEntryEventsFromCaller right.entry right.running right.code right.aligned right.bottom
    right.available right.read right.stable right.write
  have grantS i := publicKey_savedSlot_grants windows s left.available left.read left.stable left.write i
  have grantT i := publicKey_savedSlot_grants windows t right.available right.read right.stable right.write i
  have events := publicKeyEntry_tracePublic (left.entry.trans right.entry.symm) sameStack left.aligned
    right.aligned left.bottom right.bottom (fun i => (grantS i).2) (fun i => (grantT i).2)
  exact ⟨publicKeyEntryEvents s, first.1, events.symm ▸ second.1,
    by simp only [publicKeyEntryEvents, List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length,
      List.length_cons, List.length_nil]; decide +kernel⟩

theorem publicKeyEntry_linkedTracePublic {windows base s t} (left : PublicKeyEntryCall windows base s)
    (right : PublicKeyEntryCall windows base t) (sameStack : s.sp = t.sp) :
    ∃ events, LinkedReplay s events (publicKeyExpandEntry s) ∧
      LinkedReplay t events (publicKeyExpandEntry t) := by
  obtain ⟨es, a', b', _⟩ := publicKeyEntry_linkedTracePublic_count left right sameStack
  exact ⟨es, a', b'⟩

end Crypto.Ed25519.PublicKey.ARM64
