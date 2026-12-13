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
  | .macInit => ⟨.authenticate, 0x3c, .initialize, 180#64⟩
  | .macFull => ⟨.authenticate, 0x5c, .absorb, 228#64⟩
  | .macTail => ⟨.authenticate, 0xb0, .absorb, 144#64⟩
  | .macEmit => ⟨.authenticate, 0xbc, .emit, 356#64⟩
  | .sealKey => ⟨.seal, 0x60, .chaCha20, 640#64⟩
  | .sealInit => ⟨.seal, 0x6c, .initialize, 1748#64⟩
  | .sealCipher => ⟨.seal, 0x90, .chaCha20Xor, 1264#64⟩
  | .sealAad => ⟨.seal, 0xb4, .absorb, 1756#64⟩
  | .sealData => ⟨.seal, 0xd4, .absorb, 1724#64⟩
  | .sealLengths => ⟨.seal, 0x100, .absorb, 1680#64⟩
  | .sealEmit => ⟨.seal, 0x10c, .emit, 1892#64⟩
  | .openKey => ⟨.openPacket, 0x6c, .chaCha20, 276#64⟩
  | .openInit => ⟨.openPacket, 0x78, .initialize, 1384#64⟩
  | .openAad => ⟨.openPacket, 0xa4, .absorb, 1420#64⟩
  | .openData => ⟨.openPacket, 0xc4, .absorb, 1388#64⟩
  | .openLengths => ⟨.openPacket, 0xf0, .absorb, 1344#64⟩
  | .openEmit => ⟨.openPacket, 0xfc, .emit, 1556#64⟩
  | .openCipher => ⟨.openPacket, 0x140, .chaCha20Xor, 736#64⟩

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
