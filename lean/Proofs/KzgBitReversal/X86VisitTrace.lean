import Proofs.KzgBitReversal.X86TraceLoops
import Proofs.KzgBitReversal.X86Visit

namespace Crypto.KzgBitReversal.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

private def compares (bits : Nat) (s : Cpu) := execute paired (execute (reverseCode bits) (execute setupReverse s))
private def positions (bits : Nat) (s : Cpu) := execute addresses (compares bits s)

private structure VisitTraceState (base : Val) {bits : Nat} (stride : Nat) (i : Index bits) (s : Cpu) : Prop where
  initialPC : (execute setupReverse s).rip = base + 50#64
  initialLive : (execute setupReverse s).ms = none
  initialCount : (execute setupReverse s).regs.get .rcx = BitVec.ofNat 64 bits
  reversePC : (execute (reverseCode bits) (execute setupReverse s)).rip = base + 73#64
  reverseLive : (execute (reverseCode bits) (execute setupReverse s)).ms = none
  pairedPC : (compares bits s).rip = s.rip + (if i.val < (reversed bits i).val then 37#64 else 86#64)
  pairedLive : (compares bits s).ms = none
  swapped : i.val < (reversed bits i).val →
    (positions bits s).rip = base + 101#64 ∧ (positions bits s).ms = none ∧
    (positions bits s).regs.get .rsi = s.regs.get .rbx + BitVec.ofNat 64 (i.val * stride) ∧
    (positions bits s).regs.get .rdi = s.regs.get .rbx + BitVec.ofNat 64 ((reversed bits i).val * stride) ∧
    (positions bits s).regs.get .rcx = BitVec.ofNat 64 (8 * (stride / 8))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem visit_trace_state {base : Val} {bits stride : Nat} (s : Cpu) (i : Index bits) (live : s.ms = none)
    (site : s.rip = base + 41#64) (legal : CodeCanonical base) (bitsFit : bits < 64)
    (multiple : stride % 16 = 0) (ready : VisitReady stride i s) : VisitTraceState base stride i s := by
  let initialized := execute setupReverse s
  let flipped := execute (reverseCode bits) initialized
  let compared := execute paired flipped
  obtain ⟨setupRegs, setupPC, setupMem, setupLive⟩ := reverse_setup s live
  have initFrame : IndexFrame s initialized := by
    constructor <;> rw [setupRegs] <;> simp (config := {decide := true}) [Regs.get_set_ne]
  have initCount : initialized.regs.get .rcx = BitVec.ofNat 64 bits := by
    rw [setupRegs, Regs.get_set_same, ready.count]
  have start : initialized.rip = base + 50#64 := by rw [setupPC, site, BitVec.add_assoc]; rfl
  have finish : canonical (initialized.rip + 23#64) = true := by
    rw [start, BitVec.add_assoc]
    exact legal 73 (by decide)
  have reverse := reverse_loop bits initialized setupLive (by omega) initCount (by rw [start]; exact legal 50 (by decide)) finish
  have baseFrame : IndexFrame initialized flipped := by
    constructor <;> exact reverse.keeps.regs _ (by decide) (by decide) (by decide) (by decide)
  have reverseFrame := initFrame.trans baseFrame
  have revReg : flipped.regs.get .r15 = BitVec.ofNat 64 (reversed bits i).val := by
    rw [reverse.accumulator, setupRegs]
    have inputFit : i.val < 2 ^ 64 := i.isLt.trans (Nat.pow_lt_pow_right (by decide : 1 < 2) bitsFit)
    simp (config := {decide := true}) only [Regs.get_set_ne, Regs.get_set_same, ready.counter]
    change reverseWordLoop bits (BitVec.ofNat 64 i.val) (BitVec.ofNat 64 0) = _
    rw [reverse_word_loop bits i.val 0 inputFit, reverseLoop_reference]
  have pairPC : flipped.rip = base + 73#64 := by rw [reverse.pc, start, BitVec.add_assoc]; rfl
  have pairDest : canonical (flipped.rip + 54#64) = true := by
    rw [pairPC, BitVec.add_assoc]
    exact legal 127 (by decide)
  obtain ⟨pc, regs, memory, comparedLive⟩ := paired_effect flipped reverse.keeps.live pairDest
  have frame : IndexFrame s compared := reverseFrame.trans (IndexFrame.from_regs regs)
  have pointer : compared.regs.get .rbx = s.regs.get .rbx := frame.pointer
  have index : compared.regs.get .r14 = s.regs.get .r14 := frame.counter
  have size : compared.regs.get .r12 = s.regs.get .r12 := frame.size
  have finalIndex : compared.regs.get .r15 = BitVec.ofNat 64 (reversed bits i).val := by rw [regs, revReg]
  have comparison : (flipped.regs.get .r14).toNat < (flipped.regs.get .r15).toNat ↔ i.val < (reversed bits i).val := by
    have bound : 2 ^ bits < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) bitsFit
    rw [reverseFrame.counter, ready.counter, revReg, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (i.isLt.trans bound), Nat.mod_eq_of_lt ((reversed bits i).isLt.trans bound)]
  have comparedPC : compared.rip = s.rip + (if i.val < (reversed bits i).val then 37#64 else 86#64) := by
    rw [pc, reverse.pc, setupPC]
    by_cases swaps : i.val < (reversed bits i).val <;> simp [comparison, swaps, BitVec.add_assoc]
  refine ⟨start, setupLive, initCount, pairPC, reverse.keeps.live, comparedPC, comparedLive, ?_⟩
  intro swaps
  let positioned := execute addresses compared
  obtain ⟨posRegs, posPC, posMem, posLive⟩ := addresses_effect compared comparedLive
  have a : positioned.regs.get .rsi = s.regs.get .rbx + BitVec.ofNat 64 (i.val * stride) := by
    rw [posRegs]
    simp (config := {decide := true}) [Regs.get_set_ne, pointer, index, size,
      ready.counter, ready.size, BitVec.ofNat_mul]
  have b : positioned.regs.get .rdi = s.regs.get .rbx + BitVec.ofNat 64 ((reversed bits i).val * stride) := by
    rw [posRegs]
    simp (config := {decide := true}) [Regs.get_set_ne, pointer, size,
      ready.size, finalIndex, BitVec.ofNat_mul]
  have start : positioned.rip = s.rip + 60#64 := by rw [posPC, comparedPC, if_pos swaps, BitVec.add_assoc]; rfl
  have count : positioned.regs.get .rcx = BitVec.ofNat 64 (8 * (stride / 8)) := by
    rw [posRegs, Regs.get_set_same, frame.size, ready.size, show 8 * (stride / 8) = stride by omega]
  exact ⟨by change positioned.rip = _; rw [start, site, BitVec.add_assoc]; rfl, posLive, a, b, count⟩

set_option maxRecDepth 8192 in
theorem visit_trace {base : Val} {bits stride : Nat} (i : Index bits) {s t : Cpu}
    (sPC : s.rip = base + 41#64) (tPC : t.rip = base + 41#64) (legal : CodeCanonical base)
    (sLive : s.ms = none) (tLive : t.ms = none) (bitsFit : bits < 64) (strideFit : stride < 2 ^ 64)
    (multiple : stride % 16 = 0) (sReady : VisitReady stride i s) (tReady : VisitReady stride i t)
    (array : s.regs.get .rbx = t.regs.get .rbx) :
    observations (visitCode stride i) s = observations (visitCode stride i) t := by
  have a := visit_trace_state s i sLive sPC legal bitsFit multiple sReady
  have b := visit_trace_state t i tLive tPC legal bitsFit multiple tReady
  have start : observations setupReverse s = observations setupReverse t := by
    apply fragment_public reverse_setup_checked (sPC.trans tPC.symm) a.initialLive b.initialLive
    rw [reverse_setup_data, reverse_setup_data]
  have reverse := reverse_trace bits (a.initialPC.trans b.initialPC.symm) a.initialLive b.initialLive
    (by omega) a.initialCount b.initialCount
    (by rw [a.initialPC]; exact legal 50 (by decide))
    (by rw [a.initialPC, BitVec.add_assoc]; exact legal 73 (by decide))
  have compare : observations paired (execute (reverseCode bits) (execute setupReverse s)) =
      observations paired (execute (reverseCode bits) (execute setupReverse t)) := by
    apply fragment_public paired_checked (a.reversePC.trans b.reversePC.symm) a.pairedLive b.pairedLive
    rw [paired_data, paired_data]
  have samePaired : (compares bits s).rip = (compares bits t).rip := by
    rw [a.pairedPC, b.pairedPC, sPC, tPC]
  by_cases swap : i.val < (reversed bits i).val
  · obtain ⟨sp, sl, sa, sb, sc⟩ := a.swapped swap
    obtain ⟨tp, tl, ta, tb, tc⟩ := b.swapped swap
    have addr : observations addresses (compares bits s) = observations addresses (compares bits t) := by
      apply fragment_public addresses_checked samePaired sl tl
      rw [addresses_data, addresses_data]
    have data := exchange_trace (stride / 8) (sp.trans tp.symm) sl tl
      (by rw [sp]; exact legal 101 (by decide)) (by rw [sa, ta, array]) (by rw [sb, tb, array])
      (by omega) sc tc
    simp only [compares, positions] at addr data
    simp only [visitCode, if_pos swap, observations_append, execute_append, start, reverse, compare, addr, data]
  · simp only [visitCode, if_neg swap, List.append_nil, observations_append, execute_append, start, reverse, compare]

end Crypto.KzgBitReversal.X86_64
