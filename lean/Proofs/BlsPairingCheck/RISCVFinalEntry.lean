import Proofs.BlsPairingCheck.RISCVFinalBounds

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
open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)

open Crypto.BlsMillerLoop (flip)

open Crypto.BlsFinalExponentiation.RISCV64 (Constant Tables Text)

structure FinalTable (start s : CPU) (sc : BorrowScope) (l : Layout) : Prop where
  tables : Tables s start.mem
  placed : BlsFinalExponentiation.RISCV64.Placed s start.mem
  reads : ∀ p, Constant s p → start.mem.canRead p 1 = true
  cover : ∀ p, Text s p → sc.protected p
  immutable : ∀ p, Constant s p → ¬sc.exclusive p
  away : ∀ p, internal l (stack start).full p → ¬Constant s p ∧ ¬Text s p

structure FinalData (start : CPU) (sc : BorrowScope) (l : Layout) : Prop where
  table : ∀ s : CPU, s.pc = finalBase start.pc → FinalTable start s sc l
  ram : RAM l (stack start)

theorem ChildEntry.final_invocation {f : Fp12} (h : ChildEntry start sc l i k .final s)
    (data : FinalData start sc l) (v : Travel start l s)
    (perm : ∀ p, s.mem.perm p = start.mem.perm p)
    (input : Acc (memory s) l.work f) (header : (memory s).read64 l.queue = 2888#64) :
    ∃ c : BlsFinalExponentiation.RISCV64.Invocation (finalBase start.pc), c.cpu = s ∧ c.size = 2888 ∧ c.ambient = sc := by
  have a : FinalArgs l s := h.args
  have pc : s.pc = finalBase start.pc := h.target
  obtain ⟨b,g⟩ := h.final_bounds
  have valid := a.valid (st := stack start) h.access.frame
  rw [← a.input] at input
  rw [← a.work] at header
  have d := data.table s pc
  have cover (p : Word) (hit : Text s p) : s.mem.cells p = start.mem.cells p :=
    v.kept p (fun w => (d.away p w).2 hit)
  have agree : BlsFinalExponentiation.RISCV64.Agree s s.mem start.mem :=
    fun p hit => v.kept p (fun w => (d.away p w).1 hit)
  refine ⟨⟨s,s,2888,pc,⟨rfl,by change (s.reg 2).toNat % 16 = 0;rw [h.stack];exact h.aligned,h.space le_rfl,?_,?_,?_,?_,
    h.link.symm ▸ h.returned,valid,header,input.canonical,d.placed.keep cover perm,d.tables.keep agree,
    flip b.inputStack,flip b.outputStack,flip g.outputStack,
    (fun p hit => v.reads p (d.reads p hit)),b.readInput,
    (fun p hit => (h.final_access p hit).1),(fun p hit => (h.final_access p hit).2),
    (fun p hit => d.away p (h.final_writes p hit))⟩,sc,d.cover,d.immutable,h.perm⟩,rfl,rfl,rfl⟩
  · rw [final_stack,h.stack];exact data.ram.child le_rfl (by decide)
  · change Crypto.RISCV64.SailPort.RAMWindow (s.reg 10) 576
    rw [a.input]
    exact ⟨data.ram.scratch.1,by have := data.ram.scratch.2;omega⟩
  · change Crypto.RISCV64.SailPort.RAMWindow (s.reg 12) 576
    rw [a.output];exact data.ram.scratch.offset (k := 576) (by decide) (by decide)
  · change Crypto.RISCV64.SailPort.RAMWindow (s.reg 11) 2888
    rw [a.work];exact data.ram.scratch.offset (k := 1152) (by decide) (by decide)

#print axioms ChildEntry.final_invocation

end Crypto.BlsPairingCheck.RISCV64
