import Proofs.KzgDomain.RISCVFinish
import Proofs.KzgDomain.ARMValue

set_option autoImplicit false

namespace Crypto.Kzg.Domain.RISCV64

open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.KzgBitReversal (Index address address_in_arena reversed)
open Crypto.HMACSHA256.RISCV64 (enteredFrame_reg)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.Kzg.RootsOfUnity.RISCV64 (near_call_reg)
open Crypto.ARM64.Imported (read8_of_cell)

section
variable {base : Addr} {s start mid entry swapped out : CPU} {c : Invocation base s} {env : Environment base s}
  {firstEvents rootEvents callEvents bitEvents finishEvents : List (List Access)} {m mRoot mCall mBit mFinish : Machine}
  (first : FirstCall c env firstEvents m start) (root : RootsRun c env firstEvents m start rootEvents mRoot mid)
  (second : SecondCall (mid := mid) c env (firstEvents.length + rootEvents.length) mRoot callEvents mCall entry)
  (bit : ReversalRun first root second bitEvents mBit swapped)
  (finish : FinishRun (env := env) (firstEvents := firstEvents) (rootEvents := rootEvents)
    (callEvents := callEvents) (bitEvents := bitEvents) (mBit := mBit) (reversed := swapped) finishEvents mFinish out)

include first root second bit finish in
theorem permuted_value (i : Index 12) (j : Fin 32) :
    UInt8.ofBitVec (out.mem.read8 (address (s.reg 10#5) i j)) =
      (reference[i.val]'(by rw [reference_size]; exact i.isLt))[j.val] := by
  let q := address (s.reg 10#5) (reversed 12 i) j
  have p := address_in_arena (base := s.reg 10#5) (bits := 12) (stride := 32) c.tableValid i j
  have qTable : (table s).Contains q := address_in_arena (base := s.reg 10#5) (bits := 12) (stride := 32)
    c.tableValid (reversed 12 i) j
  let call := second.native_reversal first root
  have actual := congrFun (congrFun bit.result.values i) j
  change swapped.mem.read8 (address (call.cpu.reg 10#5) i j) =
    call.cpu.mem.read8 (address (call.cpu.reg 10#5) (reversed 12 i) j) at actual
  have dest : call.cpu.reg 10#5 = s.reg 10#5 := second.reverse_dest root
  rw [dest] at actual
  rw [read8_of_cell _ (finish.cells _ (.inr (.inr p))), actual, reference_at]
  change UInt8.ofBitVec ((Crypto.Kzg.Domain.ARM64.borrowedMemory (reverseScope base s) entry.mem).read8 q) = _
  rw [Crypto.Kzg.Domain.ARM64.borrowed_read8, read8_of_cell q (second.cell_eq root q (.inr (.inr qTable))),
    Crypto.Kzg.Domain.ARM64.read_entry]
  have value := root.result.value (reversed 12 i)
  have arg : (rootView base s).reg 10#5 = s.reg 10#5 := root_entry_destination s
  rw [arg] at value
  exact congrArg (fun word : Vector UInt8 32 => word[j.val]) value

private theorem root_fixed_regs (s : CPU) (r : Reg) (member : r ∈ [3#5, 4#5]) :
    (rootEntry s).reg r = s.reg r := by
  have r2 : r ≠ 2#5 := by rcases List.mem_cons.mp member with rfl | h <;> first | decide | obtain rfl := List.mem_singleton.mp h; decide
  have retained : (framed 0 s).reg r = s.reg r := by
    rw [(entered_frame_matches s).1, enteredFrame_reg _ _ _ r2]
  rw [rootEntry, rootsCall, near_call_reg, rootsReady]
  rcases List.mem_cons.mp member with rfl | h
  · simp only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
    exact retained
  · obtain rfl := List.mem_singleton.mp h
    simp only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
    exact retained

private theorem reverse_fixed_regs (s : CPU) (r : Reg) (member : r ∈ [3#5, 4#5]) :
    (reversalEntry s).reg r = s.reg r := by
  rw [reversalEntry, reversalCall, near_call_reg, reversalReady]
  rcases List.mem_cons.mp member with rfl | h
  · simp only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
    rfl
  · obtain rfl := List.mem_singleton.mp h
    simp only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
    rfl

include first root second bit finish in
theorem fixed_registers (r : Reg) (member : r ∈ [3#5, 4#5]) : out.reg r = s.reg r := by
  have keepRoot : mid.reg r = (rootView base s).reg r := by
    rcases List.mem_cons.mp member with rfl | h
    · exact root.result.globalPointer
    · obtain rfl := List.mem_singleton.mp h
      exact root.result.threadPointer
  have reverseReg : swapped.reg r = entry.reg r := by
    apply bit.result.saved
    rcases List.mem_cons.mp member with rfl | h
    · decide
    · obtain rfl := List.mem_singleton.mp h
      decide
  exact (finish.fixedRegs r member).trans (reverseReg.trans ((second.register_eq r).trans
    ((reverse_fixed_regs mid r member).trans (keepRoot.trans (root_fixed_regs s r member)))))

end
end Crypto.Kzg.Domain.RISCV64
