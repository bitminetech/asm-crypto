import Proofs.KzgG1Lincomb.RISCVInitial

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Lincomb.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)

open Crypto.Kzg.BatchInverse (Outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_outside frameMem)
variable {c : Context}

open Crypto.X25519.Invert.RISCV64 (Op DataGrants dataGrants_append)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Secp256k1.PointMul.RISCV64 (liftPoly)
theorem pointers_grants (s : CPU)
    (r : (Access.read (s.reg 12#5) .double).permitted s.mem = true)
    (w : (Access.read (s.reg 13#5) .double).permitted s.mem = true) :
    DataGrants pointers s := by
  simp (config := {decide := true}) [pointers,setupOps,DataGrants,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,Crypto.X25519.Invert.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.write,
    Crypto.RISCV64.Width.store,CPU.reg] at r w ⊢
  exact ⟨r,w⟩

theorem Ready.captureRights (h : Ready c c.entry) : DataGrants setup c.entry := by
  have a := save_effect c.entry
  have b := pointers_grants (saved c.entry) (by rw [a.shared];exact h.countRead) (by rw [a.dest];exact h.workRead)
  rw [capture_bytes,dataGrants_append]
  exact ⟨save_grants c.entry h.saveWrite,b⟩

theorem Ready.reserve (h : Ready c c.entry) (alive : Live c.entry) (input : c.req.Inputs (view c.entry)) :
    c.Path c.entry (entryEvents c) (captured c) ∧ Initialized c (captured c) ∧
    Outside c.frame.area (view c.entry) (view (captured c)) := by
  have e := initial_effect h alive input
  refine ⟨?_,e,by rw [e.memory];exact h.outside⟩
  have site : c.base = c.base + BitVec.ofNat 64 0 := by simp
  have r := h
  exact Crypto.RISCV64.Linked.fragment_replay (fragment c.base _ _ fragments.setupOK) site r.code r.exec h.captureRights

variable {s t : CPU}
open Crypto.Kzg.BatchInverse (write_of_perm exec_of_perm)
theorem Ready.next {es : Events} (h : Ready c s) (path : c.Path s es t) : Ready c t := by
  have perm := path.keeps_permissions
  refine ⟨h.layout,path.keeps_code h.code,⟨h.exec.align,(exec_of_perm perm _ _).trans h.exec.executable⟩,?_,
    fun p hp => (write_of_perm perm _ _).trans (h.write p hp)⟩
  intro p hp
  simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using
    path.keeps_access (.read p .byte) (by simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using h.read p hp)


#print axioms Ready.reserve

end Crypto.Kzg.G1Lincomb.RISCV64
