import Proofs.Poly1305.RISCV64AeadAmbient

namespace Crypto.Poly1305.RISCV64

open Crypto.Baseline
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (SailTransfer)

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

structure EncryptSailEnvironment {base : Word} (call : EncryptInvocation base) where
  legacy : call.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu
  placement : ∀ r ∈ aeadRoutines .seal,
    ChunkCodePlacement (routineInstructions r) (routineAddress base r) call.cpu.mem
  blockPlacement : ChunkCodePlacement Crypto.ChaCha20.RISCV64.blockInstructions
    (routineAddress base .chaCha20) call.cpu.mem
  codeExecutable : ∀ tick cpu r, r ∈ aeadRoutines .seal →
    cpu.mem.canExec (routineAddress base r) (Crypto.Keccak256.byteLength (routineInstructions r) + 2) = true →
    (legacy.schedule.advance tick cpu).canExec (routineAddress base r)
      (Crypto.Keccak256.byteLength (routineInstructions r) + 2) = true
  blockExecutable : ∀ tick cpu, cpu.mem.canExec (routineAddress base .chaCha20)
      (Crypto.Keccak256.byteLength Crypto.ChaCha20.RISCV64.blockInstructions + 2) = true →
    (legacy.schedule.advance tick cpu).canExec (routineAddress base .chaCha20)
      (Crypto.Keccak256.byteLength Crypto.ChaCha20.RISCV64.blockInstructions + 2) = true
  ram : ∀ p, call.scope.protected p → RAMWindow p 1


noncomputable def encryptSailTransfer : SailTransfer encryptSpecification where
  Environment := EncryptSailEnvironment
  lower env := env.legacy
  execution := fun {_base} {call} env events out actual =>
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      call.cpu events actual out ∧ StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base call env events out path
    have legal : ∀ r ∈ aeadRoutines .seal, ((routineInstructions r).all
        fun bytes => (decodeChunk bytes).any validPoly) = true := by
      intro r member
      cases r <;> simp [aeadRoutines, aeadRoutine] at member <;> decide +kernel
    have blockLegal : (Crypto.ChaCha20.RISCV64.blockInstructions.all
        fun bytes => (Crypto.ChaCha20.RISCV64.decodeChunk bytes).any validChaCha) = true := by
      decide +kernel
    have xorLegal : ((Crypto.ChaCha20.RISCV64.blockInstructions ++ Crypto.ChaCha20.RISCV64.xorInstructions).all
        fun bytes => (Crypto.ChaCha20.RISCV64.decodeChunk bytes).any validChaCha) = true := by
      decide +kernel
    have routines (r : CallRoutine) (member : r ∈ aeadRoutines .seal) :
        ScheduledCode env.legacy.schedule (routineInstructions r) (routineAddress base r) call.cpu := by
      refine ⟨call.code r member, env.placement r member, ?_, fun tick cpu => env.codeExecutable tick cpu r member⟩
      intro j hj
      exact .inl (.inr ⟨r, member, Crypto.ARM64.Imported.caller_region_contains_offset _
        (call.codeExtent r member) j hj⟩)
    have blockImage := routines .chaCha20 (by simp [aeadRoutines])
    have block : ScheduledCode env.legacy.schedule Crypto.ChaCha20.RISCV64.blockInstructions
        (routineAddress base .chaCha20) call.cpu := by
      refine ⟨block_prefix _ _ blockImage.image, env.blockPlacement, ?_, env.blockExecutable⟩
      intro j hj
      exact blockImage.held j (hj.trans_le (by decide +kernel))
    have cipher : ScheduledCode env.legacy.schedule Crypto.ChaCha20.RISCV64.xorInstructions
        (Crypto.ChaCha20.atByte (routineAddress base .chaCha20) Crypto.ChaCha20.RISCV64.xorOffset) call.cpu := by
      change ScheduledCode env.legacy.schedule (routineInstructions .chaCha20Xor)
        (routineAddress base .chaCha20 + BitVec.ofNat 64 Crypto.ChaCha20.RISCV64.xorOffset) call.cpu
      rw [← chacha_addresses]
      exact routines .chaCha20Xor (by simp [aeadRoutines])
    have facts := (path.1.placement routines block cipher (by
      intro e he a ha kind
      exact data_window_of_scope (path.2 e he a ha) env.ram kind)).1
    exact path.1.to_sail facts (fun _ _ _ => polyInstruction_of_chachaInstruction)
      legal (aeadCertificate .seal) blockLegal xorLegal blockCertificate xorCertificate env.board env.initial


namespace encrypt

noncomputable def requirements : Stateless.Requirements := encryptSailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  encryptSailTransfer.equal encrypt_symbolic_equal (fun _ => ()) (fun timed => ⟨timed.1, timed.2.1⟩)

end encrypt
end Crypto.Poly1305.RISCV64

namespace Crypto.AeadEncrypt.RISCV64.chacha20_aead_encrypt

noncomputable def requirements : Crypto.Baseline.Stateless.Requirements := Crypto.Poly1305.RISCV64.encrypt.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements := Crypto.Poly1305.RISCV64.encrypt.equal

end Crypto.AeadEncrypt.RISCV64.chacha20_aead_encrypt
