import Proofs.KzgVerifyBlobKzgProofBatch.X86RowSource
import Proofs.KzgVerifyBlobKzgProofBatch.X86CallerColumns

set_option autoImplicit false
set_option maxRecDepth 70000
set_option maxHeartbeats 24000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk rd record)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.BlsG1Neg.X86_64 (observations)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.Kzg.FrMul.X86_64 (imul_low)
open Crypto.Keccak256 (byteLength)

open Crypto.Poly1305.X86_64 (step_add_operand)

structure Preserves (s u : Cpu) : Prop where
  cfg : u.regs.get .rbx = s.regs.get .rbx
  blobs : u.regs.get .rbp = s.regs.get .rbp
  keys : u.regs.get .r12 = s.regs.get .r12
  scratch : u.regs.get .r14 = s.regs.get .r14
  out : u.regs.get .r15 = s.regs.get .r15
  count : u.regs.get .r13 = s.regs.get .r13

theorem Preserves.trans {s u t : Cpu} (one : Preserves s u) (two : Preserves u t) :
    Preserves s t :=
  ⟨two.cfg.trans one.cfg,
    two.blobs.trans one.blobs,
    two.keys.trans one.keys,
    two.scratch.trans one.scratch,
    two.out.trans one.out,
    two.count.trans one.count⟩

theorem Preserves.saved {s u : Cpu}
    (h : ∀ i : Fin 6, u.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i)) :
    Preserves s u :=
  ⟨h 0,
    h 1,
    h 2,
    h 4,
    h 5,
    h 3⟩

theorem Preserves.next (check : Check) (base : BitVec 64) (s : Cpu) :
    Preserves s (Reject.next check base s) := by
  cases check <;> constructor <;> rfl

#print axioms Preserves.trans
#print axioms Preserves.saved
#print axioms Preserves.next
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64
