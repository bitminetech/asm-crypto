import Proofs.AES128GHASH.RISCV64.Boundary
import Proofs.AES128GHASH.RISCV64.Body
import Proofs.AES128GHASH.RISCV64.EntryMemory
import Proofs.AES128GHASH.RISCV64.ReturnValues
import Proofs.HMACSHA256.ARM64Memory

namespace AES128GHASH.RV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (aligned_link)
open EthLib.Base.ByteOrder (ofBE)

def finishBody (s : CPU) : CPU := runDecoded stackLeave (runDecoded writeResult (runDecoded emptyGate s))
def runCall (s : CPU) : CPU := finishBody (runBody (runDecoded enterCode s))

structure SerialCallResult {base : Addr} (call : SerialInvocation base) (result : CPU) : Prop where
  returned : result.pc = call.cpu.reg 1#5
  stack : result.reg 2#5 = call.cpu.reg 2#5
  saved : ∀ r, preservedReg r → result.reg r = call.cpu.reg r
  output : (fullWords result.mem (stateRegion call.cpu).base).pack = call.reference
  frame : ∀ p, ¬ (frameRegion call.cpu).Contains p →
    ¬ (stateRegion call.cpu).Contains p → result.mem.cells p = call.cpu.mem.cells p

private theorem exterior_frame {base : Addr} (call : SerialInvocation base) (p : Addr)
    (outside : ¬ (frameRegion call.cpu).Contains p) : 32 ≤ (p - stackFloor call.cpu).toNat := by
  exact caller_outside_delta _ (stackRegion_valid _ _ call.stackAvailable) p outside

private theorem source_outside_frame {base : Addr} (call : SerialInvocation base) (p : Addr)
    (source : (sourceRegion call.cpu).Contains p) : ¬ (frameRegion call.cpu).Contains p :=
  fun overlap => call.ownership p (.inr overlap) (.inr (.inl source))

private theorem key_outside_frame {base : Addr} (call : SerialInvocation base) (p : Addr)
    (key : (keyRegion call.cpu).Contains p) : ¬ (frameRegion call.cpu).Contains p :=
  fun overlap => call.ownership p (.inr overlap) (.inl key)

private theorem state_outside_frame {base : Addr} (call : SerialInvocation base) (p : Addr)
    (state : (stateRegion call.cpu).Contains p) : ¬ (frameRegion call.cpu).Contains p :=
  fun overlap => call.frameState p ⟨overlap, state⟩

private theorem call_entry_reference {base : Addr} (call : SerialInvocation base) :
    bodyReference (runDecoded enterCode call.cpu) = call.reference := by
  let initial := call.cpu
  let opened := runDecoded enterCode initial
  have established := enter_effect initial
  have y : fullWords opened.mem (stateRegion initial).base = fullWords initial.mem (stateRegion initial).base := by
    apply read_word_source_agreement
    intro i hi
    have region := caller_region_contains_offset _ call.stateValid i hi
    exact entry_memory_frame initial _ (exterior_frame call _ (state_outside_frame call _ region))
  have h : fullWords opened.mem (keyRegion initial).base = fullWords initial.mem (keyRegion initial).base := by
    apply read_word_source_agreement
    intro i hi
    have region := caller_region_contains_offset _ call.keyValid i hi
    exact entry_memory_frame initial _ (exterior_frame call _ (key_outside_frame call _ region))
  have readyRolling : (limbsState opened).input = fullWords opened.mem (stateRegion initial).base := established.rolling
  have readyKey : Limbs.mk (opened.reg 16#5) (opened.reg 17#5) = fullWords opened.mem (keyRegion initial).base := by
    change Limbs.mk (opened.reg 16#5) (opened.reg 17#5) = _
    rw [established.highKey, established.lowKey]
    rfl
  have source : opened.reg 12#5 = initial.reg 12#5 := entry_keeps initial 12#5 (by decide)
  have length : count opened = count initial := entry_keeps initial 13#5 (by decide)
  have data : message opened.mem (initial.reg 12#5) (count initial).toNat =
      message initial.mem (initial.reg 12#5) (count initial).toNat := by
    have same : (List.range (count initial).toNat).map (fun i =>
        UInt8.ofBitVec (opened.mem.read8 (initial.reg 12#5 + BitVec.ofNat 64 i))) =
        (List.range (count initial).toNat).map (fun i =>
        UInt8.ofBitVec (initial.mem.read8 (initial.reg 12#5 + BitVec.ofNat 64 i))) := by
      apply List.map_congr_left
      intro i contained
      have within := caller_region_contains_offset _ call.sourceValid i (List.mem_range.mp contained)
      exact congrArg UInt8.ofBitVec
        (read8_of_cell _ (entry_memory_frame initial _ (exterior_frame call _ (source_outside_frame call _ within))))
    unfold message
    rw [same]
  change bodyReference opened = _
  unfold bodyReference
  rw [readyRolling, readyKey, y, h, source, length, data]
  rfl

private theorem untouched_at_exit (s : CPU) (r : Reg) (kept : r ∈ [3#5, 4#5, 18#5, 19#5,
    20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5]) : (runDecoded stackLeave s).reg r = s.reg r := by
  have all : ([3#5, 4#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5] : List Reg).all
      (fun r => stackLeave.all (fun op => decide (op.registerTarget ≠ some r))) = true := by decide +kernel
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  intro op hit
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp all r kept) op hit)

attribute [local irreducible] runDecoded runBody

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3600000 in
theorem run_serial_call_correct {base : Addr} (call : SerialInvocation base) : SerialCallResult call (runCall call.cpu) := by
  let initial := call.cpu
  let opened := runDecoded enterCode initial
  let processed := runBody opened
  let ready := runDecoded emptyGate processed
  let written := runDecoded writeResult ready
  let out := runDecoded stackLeave written
  have entry := enter_effect initial
  have source : opened.reg 12#5 = initial.reg 12#5 := entry_keeps initial 12#5 (by decide)
  have len : count opened = count initial := entry_keeps initial 13#5 (by decide)
  have floor : opened.reg 2#5 = stackFloor initial := entry.stack
  have apart (i : Nat) (inside : i < (count opened).toNat) :
      16 ≤ (opened.reg 12#5 + BitVec.ofNat 64 i - opened.reg 2#5).toNat := by
    rw [source, floor]
    have contained := caller_region_contains_offset _ call.sourceValid i (by rw [len] at inside; exact inside)
    exact Nat.le_trans (by decide) (exterior_frame call _ (source_outside_frame call _ contained))
  have body : BodyResult opened processed := run_body_effect opened entry.reduction apart
  have ended : (limbsState processed).input.pack = call.reference := body.hash.trans (call_entry_reference call)
  have readyEq : ready = {processed with pc := processed.pc + 288#64} := by
    unfold ready
    rw [empty_gate_effect, if_pos body.count]
  have readyReg (r : Reg) : ready.reg r = processed.reg r := congrArg (fun state => state.reg r) readyEq
  have readyMem : ready.mem = processed.mem := (congrArg CPU.mem readyEq).trans rfl
  have readyState : (limbsState ready).input.pack = (limbsState processed).input.pack := by
    change (Limbs.mk (ready.reg 14#5) (ready.reg 15#5)).pack =
      (Limbs.mk (processed.reg 14#5) (processed.reg 15#5)).pack
    rw [readyReg, readyReg]
  have result := write_result_effect ready
  have finalMem : out.mem = written.mem := (stack_leave_effect written).2.2.1
  have restore := stack_leave_effect written
  have agree (r : Reg) (a : r ∈ unchangedOnEntry) (b : r ∈ headerRegs) (c : r ∈ outputRegs) :
      written.reg r = initial.reg r :=
    (write_result_keeps ready r c).trans ((readyReg r).trans ((body.regs r b).trans (entry_keeps initial r a)))
  have writtenSP : written.reg 2#5 = stackFloor initial :=
    (write_result_keeps ready 2#5 (by decide)).trans ((readyReg 2#5).trans
      ((body.regs 2#5 (by decide)).trans floor))
  have writtenY : ready.reg 10#5 = initial.reg 10#5 :=
    (readyReg 10#5).trans ((body.regs 10#5 (by decide)).trans (entry_keeps initial 10#5 (by decide)))
  have writtenFrame (p : Addr) (outsideY : ¬ (stateRegion initial).Contains p)
      (outsideScratch : 16 ≤ (p - stackFloor initial).toNat) : written.mem.cells p = opened.mem.cells p := by
    have notOutput : 16 ≤ (p - ready.reg 10#5).toNat := by
      rw [writtenY]
      exact caller_outside_delta _ call.stateValid p outsideY
    have after := result.2.2.2 p notOutput
    have earlier : processed.mem.cells p = opened.mem.cells p := body.memory p (by rwa [floor])
    exact after.trans ((congrArg (fun m => m.cells p) readyMem).trans earlier)
  have savedWordStable (off : Nat) (above : 16 ≤ off) (fit : off + 8 ≤ 32) :
      written.mem.read64 (stackFloor initial + BitVec.ofNat 64 off) =
        opened.mem.read64 (stackFloor initial + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro i
    have address : stackFloor initial + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val =
        stackFloor initial + BitVec.ofNat 64 (off + i.val) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply writtenFrame
    · intro y
      have stackPart : (frameRegion initial).Contains
          (stackFloor initial + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val) := by
        rw [address]
        have within : off + i.val < 32 := by have h := i.isLt; omega
        exact caller_region_contains_offset _ (stackRegion_valid _ _ call.stackAvailable) _ within
      exact call.frameState _ ⟨stackPart, y⟩
    · rw [address, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have h := i.isLt; omega : off + i.val < 2 ^ 64)]
      omega
  have untouched (r : Reg) (member : r ∈ [3#5, 4#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5]) :
      out.reg r = initial.reg r := by
    have entryReg : r ∈ unchangedOnEntry := by
      have all : ([3#5, 4#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5] : List Reg).all
          (fun x => decide (x ∈ unchangedOnEntry)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp all r member)
    have headerReg : r ∈ headerRegs := by
      have all : ([3#5, 4#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5] : List Reg).all
          (fun x => decide (x ∈ headerRegs)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp all r member)
    have outputReg : r ∈ outputRegs := by
      have all : ([3#5, 4#5, 18#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5] : List Reg).all
          (fun x => decide (x ∈ outputRegs)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp all r member)
    exact (untouched_at_exit written r member).trans (agree r entryReg headerReg outputReg)
  have code : runCall initial = out := rfl
  rw [code]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have link : written.reg 1#5 = initial.reg 1#5 := agree 1#5 (by decide) (by decide) (by decide)
    change out.pc = initial.reg 1#5
    rw [show out.pc = _ from restore.2.1, link]
    exact aligned_link _ call.link
  · change out.reg 2#5 = initial.reg 2#5
    rw [show out.reg 2#5 = _ from restore.1, writtenSP, stackFloor, BitVec.sub_add_cancel]
  · intro r keep
    rcases keep with rfl | rfl | rfl | rfl | large
    · exact untouched 3#5 (by decide)
    · exact untouched 4#5 (by decide)
    · have slot : written.mem.read64 (stackFloor initial + 16#64) =
        opened.mem.read64 (stackFloor initial + 16#64) := savedWordStable 16 (by decide) (by decide)
      change out.reg 8#5 = initial.reg 8#5
      rw [show out.reg 8#5 = _ from restore.2.2.2.1, writtenSP, slot]
      exact (entry_saved_pair initial).1
    · have slot : written.mem.read64 (stackFloor initial + 24#64) =
        opened.mem.read64 (stackFloor initial + 24#64) := savedWordStable 24 (by decide) (by decide)
      change out.reg 9#5 = initial.reg 9#5
      rw [show out.reg 9#5 = _ from restore.2.2.2.2, writtenSP, slot]
      exact (entry_saved_pair initial).2
    · apply untouched
      simp only [List.mem_cons, List.not_mem_nil, or_false, ← BitVec.toNat_inj]
      simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      omega
  · change (fullWords out.mem (initial.reg 10#5)).pack = _
    rw [finalMem]
    have high : (fullWords written.mem (initial.reg 10#5)).high = ready.reg 14#5 := by
      have decoded := read_be_ethlib written.mem (initial.reg 10#5) 7
      have stored := result.1
      rw [writtenY] at stored
      exact decoded.symm.trans stored
    have low : (fullWords written.mem (initial.reg 10#5)).low = ready.reg 15#5 := by
      have decoded := read_be_ethlib written.mem (initial.reg 10#5 + 8#64) 7
      have stored := result.2.1
      rw [writtenY] at stored
      exact decoded.symm.trans stored
    unfold Limbs.pack
    rw [high, low]
    exact readyState.trans ended
  · intro p outsideStack outsideY
    change out.mem.cells p = initial.mem.cells p
    rw [finalMem]
    have exterior := exterior_frame call p outsideStack
    exact (writtenFrame p outsideY (Nat.le_trans (by decide) exterior)).trans (entry_memory_frame initial p exterior)

structure SerialResult {base : Addr} (call : Invocation base) (result : CPU) : Prop where
  returned : result.pc = call.cpu.reg 1#5
  stack : result.reg 2#5 = call.cpu.reg 2#5
  saved : ∀ r, preservedReg r → result.reg r = call.cpu.reg r
  output : (fullWords result.mem (stateRegion call.cpu).base).pack = call.reference
  frame : ∀ p, (callScope base call.cpu).protected p → ¬ (frameRegion call.cpu).Contains p →
    ¬ (stateRegion call.cpu).Contains p → result.mem.cells p = call.cpu.mem.cells p

theorem run_call_correct {base : Addr} (call : Invocation base) : SerialResult call (runCall call.cpu) := by
  have result := run_serial_call_correct call.serial
  exact ⟨result.returned, result.stack, result.saved, result.output, fun p _ => result.frame p⟩

#print axioms run_call_correct
end AES128GHASH.RV64
