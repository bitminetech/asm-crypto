import Proofs.BlsFp2Mul.RISCVBody

namespace Crypto.BlsFp2Mul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (runDecoded run_append observations observations_append linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords slice_valid)
open Crypto.BlsFp12Conjugate.RISCV64 (source target copyLoop runCopy)

def prepareCopy (s : CPU) := runDecoded setupCopy s

def afterCopy (s : CPU) := runCopy (prepareCopy s) 6

def copyData := copyLoop.take 2

def copyControl := copyLoop.drop 2

def loopTrace (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n+1 => loopTrace s n ++ observations copyLoop (runCopy s n)

def copyTrace (s : CPU) := observations setupCopy s ++ loopTrace (prepareCopy s) 6

structure CopyReady (start curr : CPU) : Prop where
  src : source curr = (layout start).work + 96#64
  dst : target curr = (layout start).destination + 48#64
  live : curr.reg 7#5 = 6#64
  atLoop : curr.pc = start.pc + 132#64

set_option maxRecDepth 18000 in
theorem copy_parts :
    copyLoop = copyData ++ copyControl ∧
    checkFragment riscvInstructions 132 copyData = true ∧
    checkFragment riscvInstructions 140 copyControl = true ∧
    sizedPhaseChecked 8 [29] [30] copyData = true ∧
    sizedPhaseChecked 8 [] [] copyControl = true ∧
    sizedPhaseChecked 8 [] [] setupCopy = true := by decide +kernel

theorem right_copy_addresses {base : Addr} (c : Invocation base) {s : CPU} (ready : CopyReady c.cpu s) :
    (copiedRegion (target s) 6).Valid ∧ (copiedRegion (source s) 6).Valid ∧
    (copiedRegion (target s) 6).Disjoint (copiedRegion (source s) 6) := by
  rw [ready.src, ready.dst]
  have v := layout_valid c
  exact ⟨coeff_valid _ v.output 1, slot_valid v 2,
    fun p both => scratch_vs_coefficient v _ v.output v.separateOut 2 1 p both.symm⟩

private theorem suffix_copy {base : Addr} (c : Invocation base) (s : CPU) (ready : CopyReady c.cpu s)
    (places : Placed c.cpu s) (allowed : Permissions c.cpu s) (n : Nat) (fits : n ≤ 6) :
    Path c.cpu s (loopTrace s n) (runCopy s n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    let curr := runCopy s n
    have earlier := ih (by omega)
    have rights := earlier.keeps_permissions allowed
    obtain ⟨dst, src, disjoint⟩ := right_copy_addresses c ready
    have loop := copy_six s ready.live dst src (Or.inr disjoint) n (by omega)
    have pc : curr.pc = c.cpu.pc + 132#64 := by
      have shape : curr.pc = _ := loop.pc
      rw [shape, if_neg (by omega : n ≠ 6), ready.atLoop]
    have p29 : curr.reg 29#5 = (layout c.cpu).work + 96#64 + BitVec.ofNat 64 (8*n) :=
      loop.src.trans (congrArg (· + BitVec.ofNat 64 (8*n)) ready.src)
    have p30 : curr.reg 30#5 = (layout c.cpu).destination + 48#64 + BitVec.ofNat 64 (8*n) :=
      loop.dst.trans (congrArg (· + BitVec.ofNat 64 (8*n)) ready.dst)
    have window : SizedWindows 8 [29] [30] curr := by
      constructor
      · intro r member off aligned room
        have same : r = 29#5 := by simpa using member
        subst r
        have address :
            curr.reg 29#5 + BitVec.ofNat 64 off = (stack c.cpu).base + BitVec.ofNat 64 (176 + 8*n + off) := by
          rw [p29, wrapper_offset]
          simp only [BitVec.ofNat_add]
          bv_omega
        rw [address]
        exact rights.stackRead _ (by omega) (by change _ ≤ 384; omega)
      · intro r member off aligned room
        have same : r = 30#5 := by simpa using member
        subst r
        rw [p30, BitVec.add_assoc, BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 by rfl,
          ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        exact rights.result _ (by omega) (by change _ ≤ 96; omega)
    have mapped := earlier.keeps_placed places
    have transfer := Path.one mapped .wrapper copy_parts.2.1 pc (sized_phase_grants window copy_parts.2.2.2.1)
    have pcc : (runDecoded copyData curr).pc = c.cpu.pc + 140#64 := by
      rw [linear_run_pc copyData _ (by decide +kernel), pc, BitVec.add_assoc]
      rfl
    have control := Path.one (transfer.keeps_placed mapped) .wrapper copy_parts.2.2.1 pcc
      (sized_phase_grants ⟨by simp, by simp⟩ copy_parts.2.2.2.2.1)
    change Path c.cpu s (loopTrace s n ++ observations copyLoop curr) (runDecoded copyLoop curr)
    rw [copy_parts.1, observations_append, run_append]
    exact earlier.append (transfer.append control)

structure CopyResult (start curr out : CPU) : Prop where
  memory : out.mem = copyWords curr.mem ((layout start).destination + 48#64) ((layout start).work + 96#64) 6
  pc : out.pc = start.pc + 150#64
  sp : out.reg 2 = (layout start).work

set_option maxRecDepth 18000 in
theorem copy_result {base : Addr} (c : Invocation base) (s : CPU) (ptrs : Pointers c.cpu s)
    (located : s.pc = c.cpu.pc + 122#64)
    (p : Placed c.cpu s) (allowed : Permissions c.cpu s) :
    Path c.cpu s (copyTrace s) (afterCopy s) ∧ CopyResult c.cpu s (afterCopy s) := by
  let ready := prepareCopy s
  obtain ⟨src, dst, count, sp, pc, mem⟩ := copy_setup s
  have sourceEq : source ready = (layout c.cpu).work + 96#64 :=
    src.trans (congrArg (· + 96#64) ptrs.work)
  have targetEq : target ready = (layout c.cpu).destination + 48#64 :=
    dst.trans (congrArg (· + 48#64) ptrs.output)
  have readyPC : ready.pc = c.cpu.pc + 132#64 := by
    have now : ready.pc = s.pc + 10#64 := pc
    rw [now, located, BitVec.add_assoc]
    rfl
  have prepared : CopyReady c.cpu ready := ⟨sourceEq, targetEq, count, readyPC⟩
  have first := Path.one p .wrapper wrapper_fragments.2.1 located
    (sized_phase_grants ⟨by simp, by simp⟩ copy_parts.2.2.2.2.2)
  have copied := suffix_copy c ready prepared (first.keeps_placed p) (first.keeps_permissions allowed) 6 (by decide)
  obtain ⟨dstV, srcV, apart⟩ := right_copy_addresses c prepared
  have answer := copy_six ready count dstV srcV (Or.inr apart) 6 (by decide)
  have finalMem : (afterCopy s).mem = copyWords s.mem ((layout c.cpu).destination + 48#64)
      ((layout c.cpu).work + 96#64) 6 := by
    have factual : (afterCopy s).mem = copyWords ready.mem (target ready) (source ready) 6 := answer.memory
    rw [factual, sourceEq, targetEq]
    rfl
  have finalPC : (afterCopy s).pc = c.cpu.pc + 150#64 := by
    have factual : (afterCopy s).pc = ready.pc + 18#64 := answer.pc
    rw [factual, readyPC, BitVec.add_assoc]
    rfl
  exact ⟨first.append copied, ⟨finalMem, finalPC, answer.stack.trans (sp.trans ptrs.work)⟩⟩

end Crypto.BlsFp2Mul.RISCV64
