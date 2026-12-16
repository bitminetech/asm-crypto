import Proofs.KzgFft.RISCVOrdinary
import Proofs.KzgFft.RISCVHalf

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
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)
variable {b : Region}

theorem Ready.readable (h : Ready c s) (z : Block c.req c.frame b)
    (j : Nat) (hj : j < 4) :
    (Access.read (b.base + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true := by
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  refine ⟨?_,caller_region_read _ _ z.valid (fun p hit => h.read p (z.readable p hit)) (8*j) 8 (by rw [z.width];omega)⟩
  have := z.aligned
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem Ready.writable (h : Ready c s) (z : Block c.req c.frame b)
    (sub : ∀ p, b.Contains p → c.frame.area.Contains p ∨ c.req.writable p)
    (j : Nat) (hj : j < 4) :
    (Access.write (b.base + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true := by
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true,beq_iff_eq]
  refine ⟨?_,caller_region_write _ _ z.valid (fun p hit => h.write p (sub p hit)) (8*j) 8 (by rw [z.width];omega)⟩
  have := z.aligned
  rw [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega


theorem perm64 {m : Arm64.Memory} {p a x : Address}
    (h : (Access.write p .double).permitted m = true) :
    (Access.write p .double).permitted (m.write64 a x) = true := by
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,Bool.and_eq_true] at h ⊢
  exact ⟨h.1,(Crypto.ARM64.Imported.canWrite_write64 _ _ _ _ _).trans h.2⟩

theorem half_grants (h : Running c s) : DataGrants halfWrite s := by
  have o := h.active.ready.layout.temporary
  have w := h.active.ready.writable o.toBlock (fun p hp => (o.writable p hp).symm)
  have a := w 0 (by decide)
  have b := w 1 (by decide)
  have d := w 2 (by decide)
  have e := w 3 (by decide)
  change (Access.write (c.frame.low + _) _).permitted _ = _ at a b d e
  rw [← h.regs.stack] at a b d e
  simp (config := {decide := true}) [DataGrants,halfWrite_bytes,halfWriteOps,
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,Crypto.X25519.Invert.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.write,
    Crypto.RISCV64.Width.store,CPU.reg] at a b d e ⊢
  exact ⟨a,perm64 b,perm64 (perm64 d),perm64 (perm64 (perm64 e))⟩

theorem half_trace (h : Running c s) {d : Context} (k : Running d t)
    (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations halfWrite s = observations halfWrite t ∧ (observations halfWrite s).length ≤ 10 := by
  simp (config := {decide := true}) [halfWrite_bytes,halfWriteOps,
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,Crypto.X25519.Invert.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.write,
    Crypto.RISCV64.Width.store,CPU.reg] at sp ⊢
  simp [sp,pc]

#print axioms half_trace
end Crypto.Kzg.Fft.RISCV64
