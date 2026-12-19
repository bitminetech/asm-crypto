import Proofs.BlsMillerLoop.RISCVSweepPublic
import Proofs.BlsMillerLoop.RISCVPath
import Proofs.BlsFp12CyclotomicPow.RISCVNativePath

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar scalar_step Op)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle zeroCycle loop loopObservations observations DataGrants)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.RISCV64 (Branch reg_zero)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Addr)

variable {start : CPU} {s t : Crypto.RISCV64.CPU} {es : Trace} {b : Buffers} {k : Stack}

theorem Path.granted (path : Path start s es t) (a : Crypto.RISCV64.Access)
    (h : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction path with
  | nil => exact h
  | append _ _ f g => exact g (f h)
  | wrapper run =>
    induction run with
    | nil => exact h
    | @step s _ op _ _ _ _ ih => exact ih (op.granted s a h)
  | child _ _ run =>
    induction run with
    | nil => exact h
    | step _ _ _ ih => exact ih (Crypto.AES128CTR.RISCV64.Op.permitted_after _ _ a h)

theorem keep_read (path : Path start s es t) (p : Word) (h : s.mem.canRead p 1 = true) :
    t.mem.canRead p 1 = true := by
  have g := path.granted (.read p .byte)
    (by simp [Crypto.RISCV64.Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one,h])
  simpa [Crypto.RISCV64.Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using g

theorem keep_write (path : Path start s es t) (p : Word) (h : s.mem.canWrite p 1 = true) :
    t.mem.canWrite p 1 = true := by
  have g := path.granted (.write p .byte)
    (by simp [Crypto.RISCV64.Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one,h])
  simpa [Crypto.RISCV64.Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using g

structure Active (start : CPU) (b : Buffers) (k : Stack) (s : Crypto.RISCV64.CPU) : Prop where
  access : BlsMillerLoop.Access b k.full (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
  placed : Mapped start s
  fits : k.fits
  top : s.reg 2 = k.body
  layout : k.link = 0 ∧ k.own = 112
  aligned : Aligned b

theorem Active.advance (h : Active start b k s) (path : Path start s es t)
    (top : t.reg 2 = s.reg 2) :
    Active start b k t := by
  exact ⟨⟨h.access.frame,fun p hit => keep_read path p (h.access.reads p hit),
    fun p hit => keep_write path p (h.access.writes p hit)⟩,
    path.mapped h.placed,h.fits,top.trans h.top,h.layout,h.aligned⟩

#print axioms Path.granted
#print axioms keep_read
#print axioms keep_write
#print axioms Active.advance

end Crypto.BlsMillerLoop.RISCV64
