import Proofs.BlsFp12Mul.RISCVOperands

namespace Crypto.BlsFp12Mul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (runDecoded run_append observations observations_append linear_run_pc DataGrants Op)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment fragment_replay)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords slice_valid)
open Crypto.BlsFp6Neg (fullRegion)
open Crypto.BlsFp12Conjugate.RISCV64 (source target copyLoop runCopy copy_prefix_effect)

theorem wrapper_path {start s : CPU} {pos : Nat} {ops : List Op} (mapped : Placed start s)
    (bytes : checkFragment riscvInstructions pos ops = true)
    (pc : s.pc = start.pc + BitVec.ofNat 64 pos) (grants : DataGrants ops s) :
    Path start s (observations ops s) (runDecoded ops s) := by
  have h := fragment_replay bytes pc (mapped.image .wrapper) (mapped.grants .wrapper) grants
  simpa only [List.append_nil] using Path.segment .wrapper h (.nil _)

theorem copy_setup (s : CPU) :
    let out := runDecoded copyArgs s
    source out = s.reg 2#5 + 576#64 ∧ target out = s.reg 9#5 + 288#64 ∧ out.reg 7#5 = 36#64 ∧
    out.reg 2#5 = s.reg 2#5 ∧ out.pc = s.pc + 12#64 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [copyArgs, address, move, source, target, runDecoded, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.reg,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, BitVec.add_assoc]

def prepareCopy (s : CPU) := runDecoded copyArgs s

def afterCopy (s : CPU) := runCopy (prepareCopy s) 36

def copyData := copyLoop.take 2

def copyControl := copyLoop.drop 2

def loopTrace (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n+1 => loopTrace s n ++ observations copyLoop (runCopy s n)

def copyTrace (s : CPU) := observations copyArgs s ++ loopTrace (prepareCopy s) 36

structure CopyReady (start curr : CPU) : Prop where
  src : source curr = workAt (layout start) 2
  dst : target curr = (layout start).result + 288#64
  live : curr.reg 7#5 = 36#64
  atLoop : curr.pc = start.pc + 170#64

set_option maxRecDepth 18000 in
theorem copy_parts :
    copyLoop = copyData ++ copyControl ∧
    checkFragment riscvInstructions 170 copyData = true ∧
    checkFragment riscvInstructions 178 copyControl = true ∧
    sizedPhaseChecked 8 [29] [30] copyData = true ∧
    sizedPhaseChecked 8 [] [] copyControl = true ∧
    checkFragment riscvInstructions 158 copyArgs = true ∧
    sizedPhaseChecked 8 [] [] copyArgs = true := by decide +kernel

theorem right_copy_addresses {base : Addr} (c : Invocation base) {s : CPU} (ready : CopyReady c.cpu s) :
    (copiedRegion (target s) 36).Valid ∧ (copiedRegion (source s) 36).Valid ∧
    (copiedRegion (target s) 36).Disjoint (copiedRegion (source s) 36) := by
  rw [ready.src, ready.dst]
  exact ⟨coefficient_valid c.resultValid 1, work_valid (valid_layout c) 2, fun p h => (valid_layout c).workOut p
    ⟨Crypto.BlsFp12Mul.work_inside (valid_layout c) 2 p h.2, coefficient_inside c.resultValid 1 p h.1⟩⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
private theorem suffix_copy {base : Addr} (c : Invocation base) (s : CPU) (ready : CopyReady c.cpu s)
    (places : Placed c.cpu s) (allowed : Context c.cpu s) (n : Nat) (fits : n ≤ 36) :
    Path c.cpu s (loopTrace s n) (runCopy s n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    let curr := runCopy s n
    have earlier := ih (by omega)

    obtain ⟨dst, src, disjoint⟩ := right_copy_addresses c ready
    have loop := copy_prefix_effect s ready.live dst src (Or.inr disjoint) n (by omega)
    have pc : curr.pc = c.cpu.pc + 170#64 := by
      have shape : curr.pc = _ := loop.pc
      rw [shape, if_neg (by omega : n ≠ 36), ready.atLoop]
    have p29 : curr.reg 29#5 = workAt (layout c.cpu) 2 + BitVec.ofNat 64 (8*n) :=
      loop.src.trans (congrArg (· + BitVec.ofNat 64 (8*n)) ready.src)
    have p30 : curr.reg 30#5 = (layout c.cpu).result + 288#64 + BitVec.ofNat 64 (8*n) :=
      loop.dst.trans (congrArg (· + BitVec.ofNat 64 (8*n)) ready.dst)
    have window : SizedWindows 8 [29] [30] curr := by
      constructor
      · intro r member off aligned room
        have same : r = 29#5 := by simpa using member
        subst r
        have address :
            curr.reg 29#5 + BitVec.ofNat 64 off = (stack c.cpu).base + BitVec.ofNat 64 (1840 + 8*n + off) := by
          rw [p29]
          change c.cpu.reg 2#5 - 1264#64 + 576#64 + BitVec.ofNat 64 (8*n) + BitVec.ofNat 64 off =
            c.cpu.reg 2#5 - 2528#64 + BitVec.ofNat 64 (1840 + 8*n + off)
          simp only [BitVec.ofNat_add]
          bv_omega
        rw [address]
        exact earlier.permission _ (allowed.grants _ (c.readStack _ (by omega) (by change _ ≤ 2528; omega)))
      · intro r member off aligned room
        have same : r = 30#5 := by simpa using member
        subst r
        have address : curr.reg 30#5 + BitVec.ofNat 64 off =
            (layout c.cpu).result + BitVec.ofNat 64 (288 + 8*n + off) := by
          rw [p30]
          simp only [BitVec.ofNat_add, BitVec.add_assoc]
        rw [address]
        exact earlier.permission _ (allowed.grants _ (c.grantsResult _ (by omega) (by change _ ≤ 576; omega)))
    have mapped := earlier.keeps_placed places
    have transfer := wrapper_path mapped copy_parts.2.1 pc (sized_phase_grants window copy_parts.2.2.2.1)
    have pcc : (runDecoded copyData curr).pc = c.cpu.pc + 178#64 := by
      rw [linear_run_pc copyData _ (by decide +kernel), pc, BitVec.add_assoc]
      rfl
    have control := wrapper_path (transfer.keeps_placed mapped) copy_parts.2.2.1 pcc
      (sized_phase_grants ⟨by simp, by simp⟩ copy_parts.2.2.2.2.1)
    change Path c.cpu s (loopTrace s n ++ observations copyLoop curr) (runDecoded copyLoop curr)
    rw [copy_parts.1, observations_append, run_append]
    exact earlier.append (transfer.append control)

structure CopyResult (start curr out : CPU) : Prop where
  memory : out.mem = copyWords curr.mem ((layout start).result + 288#64) (workAt (layout start) 2) 36
  pc : out.pc = start.pc + 188#64
  sp : out.reg 2 = (layout start).work

set_option maxRecDepth 18000 in
theorem copy_result {base : Addr} (c : Invocation base) (s : CPU) (ptrs : Pointers c.cpu s)
    (located : s.pc = c.cpu.pc + 158#64)
    (p : Placed c.cpu s) (allowed : Context c.cpu s) :
    Path c.cpu s (copyTrace s) (afterCopy s) ∧ CopyResult c.cpu s (afterCopy s) := by
  let ready := prepareCopy s
  obtain ⟨src, dst, count, sp, pc, mem⟩ := copy_setup s
  have sourceEq : source ready = workAt (layout c.cpu) 2 :=
    src.trans (congrArg (· + 576#64) ptrs.work)
  have targetEq : target ready = (layout c.cpu).result + 288#64 :=
    dst.trans (congrArg (· + 288#64) ptrs.result)
  have readyPC : ready.pc = c.cpu.pc + 170#64 := by
    have now : ready.pc = s.pc + 12#64 := pc
    rw [now, located, BitVec.add_assoc]
    rfl
  have prepared : CopyReady c.cpu ready := ⟨sourceEq, targetEq, count, readyPC⟩
  have first := wrapper_path p copy_parts.2.2.2.2.2.1 located
    (sized_phase_grants ⟨by simp, by simp⟩ copy_parts.2.2.2.2.2.2)
  have copied := suffix_copy c ready prepared (first.keeps_placed p) (allowed.after_path c first (fun p _ => congrArg (fun m => m.cells p) mem)) 36 (by decide)
  obtain ⟨dstV, srcV, apart⟩ := right_copy_addresses c prepared
  have answer := copy_prefix_effect ready count dstV srcV (Or.inr apart) 36 (by decide)
  have finalMem : (afterCopy s).mem = copyWords s.mem ((layout c.cpu).result + 288#64)
      (workAt (layout c.cpu) 2) 36 := by
    have factual : (afterCopy s).mem = copyWords ready.mem (target ready) (source ready) 36 := answer.memory
    rw [factual, sourceEq, targetEq]
    exact congrArg (fun m => copyWords m ((layout c.cpu).result + 288#64) (workAt (layout c.cpu) 2) 36) mem
  have finalPC : (afterCopy s).pc = c.cpu.pc + 188#64 := by
    have factual : (afterCopy s).pc = ready.pc + 18#64 := answer.pc
    rw [factual, readyPC, BitVec.add_assoc]
    rfl
  exact ⟨first.append copied, ⟨finalMem, finalPC, answer.stack.trans (sp.trans ptrs.work)⟩⟩

end Crypto.BlsFp12Mul.RISCV64
