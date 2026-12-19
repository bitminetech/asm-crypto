import Proofs.BlsPairingCheck.ARMReload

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
variable {other : Arm64.State}
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Arm64 (Instr)
open Crypto.ARM64.Imported (instructionObservation dataAccesses addWithCarry64_sub)
open Arm64

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMillerLoop (OneAccess)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)

variable {xs : List Pair} {answer : Bool}
open Crypto.BlsMillerLoop.ARM64 (spill Restored)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_eq_of_cells)
open Crypto.HMACSHA256.ARM64 (savedRegister restoreCode frameReturnEvents restore_code_events)
open Crypto.ARM64.Imported (ModeledCPUABI nonvolatile)
open Crypto.HMACSHA256.ARM64 (return_code restoreState restored_register)

structure Outcome (s u : Arm64.State) (xs : List Pair) : Prop where
  link : u.pc = s.readReg64 .lr
  live : u.status = .Running
  abi : ModeledCPUABI s u
  value : (memory u).read64 (buffers s).valid = if reference xs then 1 else 0
  frame : Preserves (buffers s) (ARM64.stack s).full (memory s) (memory u)

theorem BeforeReturn.outcome (h : BeforeReturn s t xs) (r : Restored s t u) : Outcome s u xs := by
  have mem : memory u = memory t := by unfold memory BlsMillerLoop.ARM64.memory;rw [r.mem]
  exact ⟨r.link,r.live,r.abi,
    by rw [mem];exact h.value,by rw [mem];exact h.outside⟩

theorem BeforeReturn.restore (h : BeforeReturn s t xs) :
    Restored s t (released t) := by
  rw [released,return_code _ _ (h.aligned) h.reads]
  refine ⟨h.word 1,h.active.live,⟨?_,?_,h.vregs,h.fpsr,h.tpidrEl0⟩,rfl⟩
  · funext i
    have all : ∀ i : Fin 13, i.val = 0 ∨
        ∃ j : Fin 12, Arm64.Reg.gpr (BitVec.ofNat 5 (18 + i.val)) = savedRegister j.val := by
      decide +kernel
    rcases all i with first | ⟨j,eq⟩
    · unfold nonvolatile
      rw [first]
      exact h.x18
    · unfold nonvolatile
      rw [eq,restored_register]
      exact h.word j
  · change t.sp + 96#64 = s.sp
    rw [h.active.top];exact BitVec.sub_add_cancel _ _

theorem BeforeReturn.releasePath (h : BeforeReturn s t xs) :
    Path s.pc t (releaseEvents t) (released t) ∧ Outcome s (released t) xs := by
  have restored := h.restore
  refine ⟨?_,h.outcome restored⟩
  exact fragment_exact (h.active.placed .wrapper) release_checked h.pos restored.live

theorem BeforeReturn.public (same : Related start other)
    (a : BeforeReturn start s xs) (b : BeforeReturn other t xs) (link : start.readReg64 .lr = other.readReg64 .lr) :
    releaseEvents s = releaseEvents t := by
  have pc : s.pc = t.pc := by rw [a.pos,b.pos,same.pc]
  have sp : s.sp = t.sp := by rw [a.active.top,b.active.top,same.stack]
  rw [a.events,b.events,pc,sp,link]

#print axioms BeforeReturn.outcome
#print axioms BeforeReturn.restore
#print axioms BeforeReturn.releasePath
#print axioms BeforeReturn.public

end Crypto.BlsPairingCheck.ARM64
