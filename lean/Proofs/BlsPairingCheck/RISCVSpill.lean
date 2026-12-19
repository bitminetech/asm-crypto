import Proofs.BlsPairingCheck.RISCVRestore

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.RISCV64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.RISCV64 (Width)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {xs : List Pair} {answer : Bool}
open Crypto.BlsMillerLoop.RISCV64 (spill Restored)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots)
open Crypto.BlsMillerLoop.RISCV64 (Reads)
open Crypto.BlsMillerLoop.RISCV64 (Pushed push_effect pushed)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsMillerLoop.RISCV64 (Writes)

structure Begin (s : Crypto.RISCV64.CPU) (sc : BorrowScope) : Prop where
  access : BlsPairingCheck.Access (buffers s) (stack s).full (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
  placed : Placed s s
  fits : (stack s).fits
  stackAligned : (stack s).child.toNat % 16 = 0
  code : CodeFixed (buffers s) s
  perm : ScopedPermissions sc s.mem
  links : ∀ site : Site, (site.linkValue s.pc).toNat % 2 = 0
  exitData : ExitData s

theorem spill_keeps (s : Crypto.RISCV64.CPU) (fit : (stack s).fits) :
    Keeps (buffers s) (stack s).full (memory s) (spill s) := by
  intro p no
  have away : ¬(stack s).localFrame.Contains p := fun hit => no (.inr (Stack.local_in fit p hit))
  apply Crypto.HMACSHA256.ARM64.writeWords_outside
  have far := caller_outside_delta _ (Stack.local_valid fit) p away
  exact Nat.le_trans (by decide : 8 * 13 ≤ 112) far

theorem Pushed.keep (p : BlsMillerLoop.RISCV64.Pushed s t) (fit : (stack s).fits) :
    Keeps (buffers s) (stack s).full (memory s) (memory t) := by
  unfold memory BlsMillerLoop.RISCV64.memory
  rw [p.mem]
  exact spill_keeps s fit

theorem pushed_args (p : Pushed s t) :
    t.reg 10 = (buffers s).pairs ∧ t.reg 11 = (buffers s).work ∧
    t.reg 12 = (buffers s).valid := by
  exact ⟨congrArg BlsMillerLoop.Buffers.f p.args,congrArg BlsMillerLoop.Buffers.pairs p.args,
    BitVec.eq_of_toNat_eq (congrArg BlsMillerLoop.Buffers.count p.args)⟩

theorem pushed_count (p : Pushed s t) (fit : (stack s).fits)
    (v : Frame (buffers s) (stack s).full) :
    (memory t).read64 (buffers s).pairs = BitVec.ofNat 64 (buffers s).count := by
  have eq := (Pushed.keep p fit).input v
  have shape : (memory s).read64 (buffers s).pairs = BitVec.ofNat 64 (buffers s).count := by
    simp [buffers]
  refine Eq.trans ?_ shape
  apply read64_eq_of_cells
  intro j
  exact eq _ ((buffers s).header_in _ (caller_region_contains_offset _ v.header j.val j.isLt))
theorem Begin.bodyAligned (e : Begin s sc) : (stack s).body.toNat % 8 = 0 := by
  have k : (stack s).body.toNat % 16 = 0 := by
    simpa [Stack.child,stack,Stack.body] using e.stackAligned
  omega

theorem Begin.writes (e : Begin s sc) : Writes s := by
  intro n hn fit
  change (Crypto.RISCV64.Access.write ((stack s).body + BitVec.ofNat 64 n) .double).permitted s.mem = true
  have w : s.mem.canWrite ((stack s).body + BitVec.ofNat 64 n) 8 = true :=
    caller_region_write _ _ (Stack.local_valid e.fits)
      (fun p hit => e.access.writes p (.inr (.inr (Stack.local_in e.fits p hit)))) _ _ fit
  simp [Crypto.RISCV64.Access.permitted,Crypto.RISCV64.Width.bytes,w]
  have := e.bodyAligned
  omega


theorem Begin.push (_e : Begin s sc) : Pushed s (pushed s) :=
  push_effect s

#print axioms spill_keeps
#print axioms Pushed.keep
#print axioms pushed_args
#print axioms pushed_count
#print axioms Begin.bodyAligned
#print axioms Begin.writes
#print axioms Begin.push

end Crypto.BlsPairingCheck.RISCV64
