import Proofs.Ed25519Verify.X86Entry
import Proofs.Ed25519Sign.X86Dispatch

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.SHA512Block.X86_64 (seedCall seedCallAccess)
open Crypto.X86_64.FieldReplay (decodeAt loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority PermittedAccesses direct_call)
open Crypto.Ed25519.PublicKey.X86_64 (fragmentPlacement_fromText observedDataGrants)
open Crypto.Ed25519.Sign.X86_64 (Replay)
open Crypto.X86_64 (ReportedAccess Event)
open private call_effects from Proofs.Ed25519Sign.X86Dispatch
open private mov based mov_effect lea_based from Proofs.Ed25519Sign.X86Stages

def decoderBase (base : Val) : Val := base + 0x1130#64

def decoderSetup : List Instr :=
  [mov .rbx .rdi, mov .rbp .rsi, mov .r12 .rdx, mov .r13 .rcx, mov .rdi .rbx,
    based .rsi .rsp 0 4]

def decoderBranch : Instr := seedCall 0x1107#64

set_option maxRecDepth 12000 in
theorem decoder_call_decodes :
    ((image.drop 7).take 7).mapM decode = some (decoderSetup ++ [decoderBranch]) := by
  decide +kernel

def decodeReady (s : Cpu) : Cpu := execute decoderSetup s

def decodeEntry (s : Cpu) : Cpu := step decoderBranch (decodeReady s)

theorem decoder_setup (s : Cpu) (live : s.ms = none) :
    decodeReady s = {s with
      regs := (((((s.regs.set .rbx (s.regs.get .rdi)).set .rbp (s.regs.get .rsi)).set
        .r12 (s.regs.get .rdx)).set .r13 (s.regs.get .rcx)).set .rdi
          (s.regs.get .rdi)).set .rsi (s.regs.get .rsp)
      rip := s.rip + 19#64} := by
  simp (config := {decide := true}) [decodeReady, decoderSetup, execute, mov_effect, lea_based,
    live, Regs.get_set_ne, BitVec.add_assoc]

theorem decoder_enter (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + 17#64) (canon : canonical (decoderBase base) = true) :
    decodeEntry s = {decodeReady s with
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + 41#64)
      regs := (decodeReady s).regs.set .rsp (s.regs.get .rsp - 8#64)
      rip := decoderBase base} := by
  have setup := decoder_setup s live
  have here : (decodeReady s).rip = base + 36#64 := by rw [setup, pc, BitVec.add_assoc]; rfl
  have dest : (decodeReady s).rip + 5#64 + 0x1107#64 = decoderBase base := by
    rw [here, decoderBase, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have ready : (decodeReady s).ms = none := by rw [setup]; exact live
  unfold decodeEntry
  rw [decoderBranch, show step (seedCall 0x1107#64) (decodeReady s) = _ from
    direct_call (decodeReady s) _ ready (dest.symm ▸ canon), dest]
  have mem : (decodeReady s).mem = s.mem := by rw [setup]
  have sp : (decodeReady s).regs.get .rsp = s.regs.get .rsp := by
    simp (config := {decide := true}) only [setup, Regs.get_set_ne]
  simp only [Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem, sp, mem, here, BitVec.add_assoc]
  rfl

def decoderTrace (base sp : Val) : List Event :=
  Crypto.Ed25519.Sign.X86_64.setupTrace (base + 17#64) decoderSetup ++
    [(base + 36#64, decoderBranch, [⟨true, sp - 8#64, 8⟩])]

private theorem decode_setup_trace (base : Val) (s : Cpu) (pc : s.rip = base + 17#64)
    (live : s.ms = none) :
    Crypto.SHA512Block.X86_64.blockObservation decoderSetup s =
      Crypto.Ed25519.Sign.X86_64.setupTrace (base + 17#64) decoderSetup := by
  simp (config := {decide := true}) [decoderSetup,
    Crypto.SHA512Block.X86_64.blockObservation, Crypto.Ed25519.Sign.X86_64.setupTrace,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    mov, based, mov_effect, lea_based, live, pc, step, Cpu.stopped, wellFormed2, Operand.isMem, Operand.locked, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg]

set_option maxRecDepth 12000 in
theorem decoder_call_replay {scope : BorrowScope} {base : Val} {s : Cpu} {authority : Authority}
    (pc : s.rip = base + 17#64) (live : s.ms = none) (text : loaded image base s)
    (code : CodeAuthority image base authority) (rights : ScopedAuthority scope authority)
    (owned : ∀ j < byteLength image, scope.protected (base + BitVec.ofNat 64 j))
    (slot : ∀ j < 8, scope.exclusive (s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j))
    (canon : canonical (decoderBase base) = true) :
    Replay scope s (decoderTrace base (s.regs.get .rsp)) (decodeEntry s) := by
  have setup := decoder_setup s live
  have sameMem : (decodeReady s).mem = s.mem := by rw [setup]
  have ready : (decodeReady s).ms = none := by rw [setup]; exact live
  have sp : (decodeReady s).regs.get .rsp = s.regs.get .rsp := by
    simp (config := {decide := true}) only [setup, Regs.get_set_ne]
  have site : (decodeReady s).rip = base + 36#64 := by rw [setup, pc, BitVec.add_assoc]; rfl
  have dest : (decodeReady s).rip + 5#64 + 0x1107#64 = decoderBase base := by
    rw [site, decoderBase, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have runShape : run decoderSetup s = decodeReady s := rfl
  have grants : observedDataGrants authority decoderSetup s := by
    simp only [decoderSetup, observedDataGrants]
    repeat' first | exact ⟨[], rfl, by simp⟩ | constructor
  have path := fragmentPlacement_fromText (decoder := decode) (code := decoderSetup) (off := 17)
    (by decide +kernel) (by simpa using pc) text code grants (runShape.symm ▸ ready)
  obtain ⟨events, replay⟩ := path.replay
  have observation := Crypto.Ed25519.Sign.X86_64.seed_events replay
  rw [runShape] at replay
  have stillText : loaded image base (decodeReady s) := by
    unfold loaded
    rw [sameMem]
    exact text
  have fetched := Crypto.X86_64.FieldReplay.fetch_loaded (decoder := decode)
    (off := 36) stillText site (by decide +kernel)
    (show decodeAt decode image 36 = some decoderBranch by decide +kernel)
  have access : CallAccess scope (ReportedAccess (decodeReady s).rip decoderBranch
      (seedCallAccess (decodeReady s))) := by
    refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
    · rintro p (⟨j, small, rfl⟩ | ⟨a, seen, read, _⟩)
      · rw [site, BitVec.add_assoc, ← BitVec.ofNat_add]
        have extent : 41 ≤ byteLength image := by decide +kernel
        change j < 5 at small
        exact owned _ (by omega)
      · rw [seedCallAccess, List.mem_singleton] at seen
        subst a
        cases read
    · rintro p ⟨a, seen, _, j, small, rfl⟩
      rw [seedCallAccess, List.mem_singleton] at seen
      subst a
      change scope.exclusive ((decodeReady s).regs.get .rsp - 8#64 + BitVec.ofNat 64 j)
      rw [sp]
      exact slot j small
  have call : Replay scope (decodeReady s)
      [((decodeReady s).rip, decoderBranch, seedCallAccess (decodeReady s))] (decodeEntry s) :=
    .step ⟨decode, image, base, owned, fetched⟩ ready (call_effects _ _ ready (dest.symm ▸ canon))
      access (.nil _)
  have shape := observation.trans (decode_setup_trace base s pc live)
  rw [shape] at replay
  rw [site, seedCallAccess, sp] at call
  exact (Replay.ofSeed replay rights owned).append call

end Crypto.Ed25519.Verify.X86_64
