import Proofs.BlsPairingCheck.ARMFinalBounds

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)

open Crypto.BlsMillerLoop (flip)

open Crypto.BlsFinalExponentiation.ARM64 (Placement TableData Constant imageRegion)

structure FinalData (start : Arm64.State) (l : Layout) : Prop where
  placement : Placement (finalBase start.pc)
  tables : TableData (finalBase start.pc) start.mem
  reads : ∀ p, Constant (finalBase start.pc) p → start.mem.canRead p 1 = true
  away : ∀ p, internal l (stack start).full p → ¬Constant (finalBase start.pc) p ∧
    ∀ j, ¬(imageRegion (finalBase start.pc) j).Contains p

theorem ChildEntry.final_invocation {f : Fp12} (h : ChildEntry start l i k .final s)
    (data : FinalData start l) (v : Travel start l s)
    (input : Acc (memory s) l.work f) (header : (memory s).read64 l.queue = 2888#64) :
    ∃ c : BlsFinalExponentiation.ARM64.Invocation (finalBase start.pc), c.cpu = s ∧ c.size = 2888 := by
  have a : FinalArgs l s := h.args
  have pc : s.pc = finalBase start.pc := h.target
  obtain ⟨b,g⟩ := h.final_bounds
  have valid := a.valid (st := stack start) h.access.frame
  rw [← a.input] at input
  rw [← a.work] at header
  exact ⟨⟨s,2888,pc,h.live,h.spAligned,h.space le_rfl,h.link.symm ▸ h.returned,valid,
    header,input.canonical,data.placement,fun j => h.placed (.final j),
    data.tables.keep data.placement (fun p hit => v.kept p (fun w => (data.away p w).1 hit)),
    flip b.inputStack,flip b.outputStack,flip g.outputStack,
    (fun p hit => v.reads p (data.reads p hit)),b.readInput,
    (fun p hit => (h.final_access p hit).1),(fun p hit => (h.final_access p hit).2),
    (fun p hit => data.away p (h.final_writes p hit))⟩,rfl,rfl⟩

#print axioms ChildEntry.final_invocation

end Crypto.BlsPairingCheck.ARM64
