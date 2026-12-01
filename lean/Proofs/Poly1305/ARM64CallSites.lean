import Proofs.Poly1305.ARM64Linked

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

structure CallSite where
  caller : LinkedRoutine
  offset : Nat
  callee : LinkedRoutine
  displacement : Word

inductive CallId
  | macInit | macFull | macTail | macEmit
  | sealKey | sealInit | sealCipher | sealAad | sealData | sealLengths | sealEmit
  | openKey | openInit | openAad | openData | openLengths | openEmit | openCipher

def CallId.site : CallId → CallSite
  | .macInit => ⟨.authenticate, 0x3c, .initialize, 148#64⟩
  | .macFull => ⟨.authenticate, 0x50, .absorb, 208#64⟩
  | .macTail => ⟨.authenticate, 0x9c, .absorb, 132#64⟩
  | .macEmit => ⟨.authenticate, 0xa8, .emit, 344#64⟩
  | .sealKey => ⟨.seal, 0x60, .chaCha20, 560#64⟩
  | .sealInit => ⟨.seal, 0x6c, .initialize, 1636#64⟩
  | .sealCipher => ⟨.seal, 0x90, .chaCha20Xor, 1184#64⟩
  | .sealAad => ⟨.seal, 0xa8, .absorb, 1656#64⟩
  | .sealData => ⟨.seal, 0xbc, .absorb, 1636#64⟩
  | .sealLengths => ⟨.seal, 0xdc, .absorb, 1604#64⟩
  | .sealEmit => ⟨.seal, 0xe8, .emit, 1816#64⟩
  | .openKey => ⟨.openPacket, 0x6c, .chaCha20, 228#64⟩
  | .openInit => ⟨.openPacket, 0x78, .initialize, 1304#64⟩
  | .openAad => ⟨.openPacket, 0x98, .absorb, 1352#64⟩
  | .openData => ⟨.openPacket, 0xac, .absorb, 1332#64⟩
  | .openLengths => ⟨.openPacket, 0xcc, .absorb, 1300#64⟩
  | .openEmit => ⟨.openPacket, 0xd8, .emit, 1512#64⟩
  | .openCipher => ⟨.openPacket, 0x11c, .chaCha20Xor, 724#64⟩

def CallSite.Valid (p : CallSite) : Prop :=
  p.offset < 2 ^ 64 ∧ p.caller.decode p.offset = some (.bl p.displacement) ∧
    BitVec.ofNat 64 p.caller.offset + (BitVec.ofNat 64 p.offset + p.displacement) = BitVec.ofNat 64 p.callee.offset

set_option maxHeartbeats 12000000 in
theorem CallId.valid (id : CallId) : id.site.Valid := by
  cases id <;> unfold CallSite.Valid <;> decide +kernel

def CallId.enter (id : CallId) (s : Arm64.State) : Arm64.State := execute (.bl id.site.displacement) s

theorem CallId.fetched {base : Word} (id : CallId) (s : Arm64.State)
    (pc : s.pc = id.site.caller.address base + BitVec.ofNat 64 id.site.offset)
    (code : (id.site.caller.program base).CodeLoaded s.mem) (live : s.status = .Running) :
    let called := id.enter s
    LinkedExecution base s [instructionObservation (.bl id.site.displacement) s] called ∧
      called.pc = id.site.callee.address base ∧
      called.readReg64 .lr = id.site.caller.address base + BitVec.ofNat 64 (id.site.offset + 4) ∧
      called.sp = s.sp ∧ called.mem = s.mem :=
  linked_call pc id.valid.1 code live id.valid.2.1 id.valid.2.2

end Crypto.Poly1305.ARM64
