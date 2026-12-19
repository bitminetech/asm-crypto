import Proofs.BlsPairingCheck.ARMRestore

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
open Crypto.BlsMillerLoop.ARM64 (Pushed push_effect pushed)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (saveCode save_code_events)
open Crypto.BlsMillerLoop.ARM64 (Writes)

structure Begin (s : Arm64.State) : Prop where
  access : BlsPairingCheck.Access (buffers s) (stack s).full (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
  placed : ∀ i, (programAt s.pc i).CodeLoaded s.mem
  fits : (stack s).fits
  stackAligned : (stack s).child.toNat % 16 = 0
  live : s.status = .Running
  links : ∀ site : Site, (site.linkValue s.pc).toNat % 4 = 0
  aligned : s.spAligned = true
  exitData : ExitData s

theorem spill_keeps (s : Arm64.State) (fit : (stack s).fits) :
    Keeps (buffers s) (stack s).full (memory s) (spill s) := by
  intro p no
  have away : ¬(stack s).localFrame.Contains p := fun hit => no (.inr (Stack.local_in fit p hit))
  apply Crypto.HMACSHA256.ARM64.writeWords_outside
  have far := caller_outside_delta _ (Stack.local_valid fit) p away
  exact far

theorem Pushed.keep (p : BlsMillerLoop.ARM64.Pushed s t) (fit : (stack s).fits) :
    Keeps (buffers s) (stack s).full (memory s) (memory t) := by
  unfold memory BlsMillerLoop.ARM64.memory
  rw [p.mem]
  exact spill_keeps s fit

theorem pushed_args (p : Pushed s t) :
    t.readReg64 .x0 = (buffers s).pairs ∧ t.readReg64 .x1 = (buffers s).work ∧
    t.readReg64 .x2 = (buffers s).valid := by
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
theorem Begin.bodyAligned (e : Begin s) : (s.sp - 96#64) &&& 15#64 = 0#64 := by
  have sa : (s.sp - 96#64).toNat % 16 = 0 := by
    simpa [Stack.child,Stack.body,stack] using e.stackAligned
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (s.sp - 96#64).toNat &&& (2^4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact sa


theorem Begin.writes (e : Begin s) : Writes s :=
  BlsMiller.word_writes (m := s.mem) (n := 12) (Stack.local_valid e.fits)
    (fun p hit => e.access.writes p (.inr (.inr (Stack.local_in e.fits p hit)))) (Nat.le_refl 96)

theorem Begin.push (e : Begin s) : Pushed s (pushed s) :=
  push_effect s e.aligned e.bodyAligned e.writes

#print axioms spill_keeps
#print axioms Pushed.keep
#print axioms pushed_args
#print axioms pushed_count
#print axioms Begin.bodyAligned
#print axioms Begin.writes
#print axioms Begin.push

end Crypto.BlsPairingCheck.ARM64
