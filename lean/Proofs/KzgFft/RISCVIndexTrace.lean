import Proofs.KzgFft.RISCVWritePath

set_option autoImplicit false
namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.Kzg.Fft.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op runCode observations DataGrants scalar)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : CPU}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

theorem index_trace (h : Running c s) {d : Context} (k : Running d t)
    (pc : s.pc = t.pc) :
    observations indices s = observations indices t ∧ (observations indices s).length ≤ 24 := by
  simp (config := {decide := true}) [indices_bytes,indicesOps,pc,
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,Crypto.X25519.Invert.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.write,
    Crypto.RISCV64.Width.store,CPU.reg]

theorem direction_trace (h : Running c s) {d : Context} (k : Running d t)
    (pc : s.pc = t.pc) (inv : c.req.inverse = d.req.inverse) :
    observations direction s = observations direction t ∧ (observations direction s).length ≤ 2 := by
  simp (config := {decide := true}) [direction_bytes,directionOps,pc,
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,Crypto.X25519.Invert.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.write,
    Crypto.RISCV64.Width.store,CPU.reg]

theorem invert_trace (pc : s.pc = t.pc) :
    observations invertIndex s = observations invertIndex t ∧ (observations invertIndex s).length ≤ 5 := by
  simp (config := {decide := true}) [invertIndex_bytes,invertIndexOps,pc,
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,Crypto.X25519.Invert.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.write,
    Crypto.RISCV64.Width.store,CPU.reg]

#print axioms index_trace
end Crypto.Kzg.Fft.RISCV64
