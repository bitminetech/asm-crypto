import Proofs.BlsG1AddAffine.RISCVEmitCopy
import Proofs.BlsG1AddAffine.ARMZeroOutput

set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 4500000

namespace Crypto.BlsG1AddAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg reg_zero reg_put reg_advance pc_advance pc_put)
open Crypto.Poly1305.RISCV64 (Op execute scalar)
open Crypto.AES128CTR.RISCV64 (observations DataGrants DataOperand FixedOperands)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsFp12Conjugate (slice slice_valid)
open Crypto.BlsG1Double (pointRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)

def zeroSetup : List Op := [scalar (.addi 30 9 96#64) 4,scalar (.addi 7 0 6#64) 2]
def zeroCycle : List Op :=
  [scalar (.store .double 0 30 0#64) 4,scalar (.addi 30 30 8#64) 2,
    scalar (.addi 7 7 (-1#64)) 2, scalar (.branch .ne 7 0 (-8#64)) 4]

def zeroLoop (s : CPU) : Nat → CPU
  | 0 => s
  | n+1 => execute zeroCycle (zeroLoop s n)

def zeroObservations (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n+1 => zeroObservations s n ++ observations (aesOps zeroCycle) (zeroLoop s n)

private theorem zero_fragments :
    checkFragment riscvInstructions 0x16a (aesOps zeroSetup) = true ∧
    checkFragment riscvInstructions 0x170 (aesOps zeroCycle) = true := by decide +kernel

private theorem step_store (s : CPU) :
    (scalar (.store .double 0 30 0#64) 4).step s =
      (s.advance 4).write (s.mem.write64 (s.reg 30#5) 0#64) := by
  change (s.advance 4).write (s.mem.write64 (s.reg 30#5+0#64) (s.reg 0#5)) = _
  rw [BitVec.add_zero,show s.reg 0#5 = 0#64 from reg_zero s]

private theorem step_addi (s : CPU) (r : Reg) (d : Addr) :
    (scalar (.addi r r d) 2).step s = (s.advance 2).put r (s.reg r+d) := rfl

private theorem step_branch (s : CPU) :
    (scalar (.branch .ne 7 0 (-8#64)) 4).step s =
      if s.reg 7#5 = 0#64 then s.advance 4 else {s with pc := s.pc-8#64} := by
  simp [scalar,Crypto.Poly1305.RISCV64.scalar,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    show s.reg 0#5 = 0#64 from reg_zero s,BitVec.sub_eq_add_neg]


private theorem zero_state (s : CPU) :
    execute zeroCycle s =
      {((s.put 30#5 (s.reg 30#5+8#64)).put 7#5 (s.reg 7#5-1#64)) with
        pc := if s.reg 7#5 = 1#64 then s.pc+12#64 else s.pc,
        mem := s.mem.write64 (s.reg 30#5) 0#64} := by
  change (scalar (.branch .ne 7 0 (-8#64)) 4).step
    ((scalar (.addi 7 7 (-1#64)) 2).step
      ((scalar (.addi 30 30 8#64) 2).step ((scalar (.store .double 0 30 0#64) 4).step s))) = _
  rw [step_store,step_addi,step_addi,step_branch]
  simp (config := {decide := true}) only [reg_put,reg_advance,Crypto.RISCV64.reg_write,if_true,if_false,
    Crypto.RISCV64.pc_write,pc_put,pc_advance,BitVec.add_assoc,← BitVec.sub_eq_add_neg]
  by_cases stop : s.reg 7#5 = 1#64
  · have h : s.reg 7#5-1#64 = 0#64 := by rw [stop]; rfl
    have hSource : s.reg 7 - 1#64 = 0#64 := h
    rw [if_pos hSource,if_pos stop]
    simp [CPU.advance,CPU.write,CPU.put,BitVec.add_assoc]
  · have h : s.reg 7#5-1#64 ≠ 0#64 := by intro z; apply stop; bv_omega
    have hSource : s.reg 7 - 1#64 ≠ 0#64 := h
    rw [if_neg hSource,if_neg stop]
    simp [CPU.advance,CPU.write,CPU.put,BitVec.add_assoc,BitVec.sub_eq_add_neg]

private theorem zero_cycle (s : CPU) :
    let next := execute zeroCycle s
    next.mem = s.mem.write64 (s.reg 30#5) 0#64 ∧ next.reg 30#5 = s.reg 30#5+8#64 ∧
    next.reg 7#5 = s.reg 7#5-1#64 ∧ next.reg 2#5 = s.reg 2#5 ∧
    next.pc = if s.reg 7#5 = 1#64 then s.pc+12#64 else s.pc := by
  rw [zero_state]
  let moved := (s.put 30#5 (s.reg 30#5+8#64)).put 7#5 (s.reg 7#5-1#64)
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · change moved.reg 30#5 = _
    simp (config := {decide := true}) only [moved,reg_put,if_true,if_false]
  · change moved.reg 7#5 = _
    simp (config := {decide := true}) only [moved,reg_put,if_true,if_false]
  · change moved.reg 2#5 = _
    simp (config := {decide := true}) only [moved,reg_put,if_true,if_false]

private theorem zero_prefix (s : CPU) (count : s.reg 7#5 = 6#64) (n : Nat) (fits : n ≤ 6) :
    let next := zeroLoop s n
    next.mem = writeWords s.mem (s.reg 30#5) (fun _ => 0) n ∧
    next.reg 30#5 = s.reg 30#5+BitVec.ofNat 64 (8*n) ∧
    next.reg 7#5 = 6#64-BitVec.ofNat 64 n ∧ next.reg 2#5 = s.reg 2#5 ∧
    next.pc = if n = 6 then s.pc+12#64 else s.pc := by
  induction n with
  | zero => exact ⟨rfl,by simp [zeroLoop],by simpa using count,rfl,rfl⟩
  | succ n ih =>
    let mid := zeroLoop s n
    obtain ⟨mem,dst,ctr,sp,pc⟩ := ih (by omega)
    obtain ⟨writes,inc,decr,same,branch⟩ := zero_cycle mid
    change (execute zeroCycle mid).mem = _ ∧ (execute zeroCycle mid).reg 30#5 = _ ∧
      (execute zeroCycle mid).reg 7#5 = _ ∧ (execute zeroCycle mid).reg 2#5 = _ ∧
      (execute zeroCycle mid).pc = _
    refine ⟨by rw [writes,mem,dst]; rfl, ?_, ?_, same.trans sp, ?_⟩
    · rw [inc,dst,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    · rw [decr,ctr,BitVec.sub_sub,BitVec.ofNat_add]
    · rw [branch,pc,if_neg (by omega : n ≠ 6),ctr]
      have check : 6#64-BitVec.ofNat 64 n = 1#64 ↔ n+1 = 6 := by
        constructor
        · intro eq
          have h := BitVec.sub_add_cancel (6#64) (BitVec.ofNat 64 n)
          rw [eq,BitVec.add_comm] at h
          change BitVec.ofNat 64 n+BitVec.ofNat 64 1 = _ at h
          rw [← BitVec.ofNat_add] at h
          have values := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n+1 < 2^64)] at values
          exact values
        · intro eq
          have : n = 5 := by omega
          subst n
          decide
      by_cases last : n+1 = 6
      · rw [if_pos last,if_pos (check.mpr last)]
      · rw [if_neg last,if_neg (mt check.mp last)]

def zeroed (s : CPU) := zeroLoop (execute zeroSetup s) 6
def zeroTrace (s : CPU) := observations (aesOps zeroSetup) s ++ zeroObservations (execute zeroSetup s) 6

structure ZeroDone {base : Addr} (c : Invocation base) (s out : CPU) : Prop where
  pc : out.pc = c.cpu.pc+0x17c#64
  stack : out.reg 2#5 = s.reg 2#5
  memory : out.mem = writeWords s.mem ((layout c.cpu).destination+96#64) (fun _ => 0) 6
  frame : ∀ p, ¬(slice (pointRegion (layout c.cpu).destination) 96 48).Contains p → out.mem.cells p = s.mem.cells p

theorem zero_path {base : Addr} (c : Invocation base) {s : CPU}
    (pc : s.pc = c.cpu.pc+0x16a#64) (output : s.reg 9#5 = (layout c.cpu).destination)
    (placed : Placed c.cpu s) (rights : ∀ a : Access, a.permitted c.cpu.mem = true → a.permitted s.mem = true) :
    Path c.cpu s (zeroTrace s) (zeroed s) ∧ ZeroDone c s (zeroed s) := by
  let start := execute zeroSetup s
  have setup : start.pc = c.cpu.pc+0x170#64 ∧ start.reg 30#5 = (layout c.cpu).destination+96#64 ∧
      start.reg 7#5 = 6#64 ∧ start.reg 2#5 = s.reg 2#5 ∧ start.mem = s.mem := by
    simp [start,zeroSetup,execute,scalar,Crypto.Poly1305.RISCV64.scalar,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,reg_put,reg_advance,pc_advance,
      show s.reg 0#5 = 0#64 from reg_zero s,pc,output,BitVec.add_assoc]
  obtain ⟨startPC,startDst,startCount,startSP,startMem⟩ := setup
  have head := fragment_path placed (show s.pc = c.cpu.pc+BitVec.ofNat 64 0x16a from pc) zero_fragments.1
    (DataGrants.no_memory _ _ (by decide +kernel))
  have path (n : Nat) (fits : n ≤ 6) :
      Path c.cpu start (zeroObservations start n) (zeroLoop start n) := by
    induction n with
    | zero => exact .nil _
    | succ n ih =>
      let mid := zeroLoop start n
      have prev := ih (by omega)
      obtain ⟨mem,ptr,_,_,branch⟩ := zero_prefix start startCount n (by omega)
      have currentPC : mid.pc = c.cpu.pc+BitVec.ofNat 64 0x170 := by
        rw [branch,if_neg (by omega : n ≠ 6),startPC]
      have grant : DataGrants (aesOps zeroCycle) mid := by
        refine ⟨?_,DataGrants.no_memory _ _ rfl⟩
        change ((Access.write (mid.reg 30#5+0#64) .double).permitted mid.mem && true) = true
        rw [Bool.and_true]
        apply (head.append prev).keeps_grant
        apply rights
        rw [BitVec.add_zero,ptr,startDst]
        change (Access.write ((layout c.cpu).destination+BitVec.ofNat 64 96+BitVec.ofNat 64 (8*n)) .double).permitted c.cpu.mem = true
        rw [BitVec.add_assoc,← BitVec.ofNat_add]
        exact c.writeOutput _ (by omega) (by change 96+8*n+8 ≤ 144; omega)
      have next := fragment_path ((head.append prev).keeps_placed placed) currentPC zero_fragments.2 grant
      exact prev.append next
  obtain ⟨mem,_,_,sp,ret⟩ := zero_prefix start startCount 6 (by decide)
  have stored : (zeroed s).mem = writeWords s.mem ((layout c.cpu).destination+96#64) (fun _ => 0) 6 := by
    rw [zeroed,mem,startMem,startDst]
  refine ⟨head.append (path 6 (by decide)), ⟨?_,sp.trans startSP,stored,?_⟩⟩
  · rw [zeroed,ret,if_pos rfl,startPC,BitVec.add_assoc]
    rfl
  · intro p away
    rw [stored]
    exact writeWords_outside _ _ _ _ p (caller_outside_delta _
      (slice_valid _ 96 48 c.outputValid (by change _ ≤ 144; decide) (by decide)) p away)

end Crypto.BlsG1AddAffine.RISCV64
