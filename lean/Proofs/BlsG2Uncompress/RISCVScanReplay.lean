import Proofs.BlsG2Uncompress.RISCVCheckedFragments
import Proofs.AES128CTR.RISCV64OperandGrants

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (DataGrants observations runDecoded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

theorem scan_linked {base : Addr} (s : CPU)
    (pc : s.pc = base + 0x3c#64) (image : CodeLoadedAt base s)
    (entry : CodeGrants riscvInstructions base s) (data : DataGrants tailScan s) :
    Replay base s (observations tailScan s) (execute tailScan s) := by
  exact fragment_replay tail_scan_checked pc image entry data

theorem scan_linked_ethlib {base : Addr} (s : CPU)
    (pc : s.pc = base + 0x3c#64) (image : CodeLoadedAt base s)
    (entry : CodeGrants riscvInstructions base s) (data : DataGrants tailScan s) :
    Replay base s (observations tailScan s) (execute tailScan s) ∧
      ((execute tailScan s).reg 5#5 = 0#64 ↔
        EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
          (Crypto.BlsG2Uncompress.ARM64.readMemoryBytes s.mem (s.reg 9#5))) 1 = true) := by
  refine ⟨scan_linked s pc image entry data, ?_⟩
  rw [(scan_tail s).value]
  exact scanned_infinity_bytes s.mem (s.reg 9#5)


open Crypto.AES128CTR.RISCV64 (Op DataOperand FixedOperands checkFixedOperands)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem scan_fixed : FixedOperands [9#5] tailScan :=
  FixedOperands.of_check (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem scan_operands : tailScan.filterMap Op.memoryOperand =
    [⟨false, 9#5, 0#64, .word⟩, ⟨false, 9#5, 4#64, .word⟩,
     ⟨false, 9#5, 8#64, .double⟩, ⟨false, 9#5, 16#64, .double⟩,
     ⟨false, 9#5, 24#64, .double⟩, ⟨false, 9#5, 32#64, .double⟩,
     ⟨false, 9#5, 40#64, .double⟩,
     ⟨false, 9#5, 48#64, .double⟩, ⟨false, 9#5, 56#64, .double⟩,
     ⟨false, 9#5, 64#64, .double⟩, ⟨false, 9#5, 72#64, .double⟩,
     ⟨false, 9#5, 80#64, .double⟩, ⟨false, 9#5, 88#64, .double⟩] := by decide +kernel

theorem scan_grants (s : CPU)
    (readable : ∀ a ∈ tailScan.filterMap Op.memoryOperand,
      (a.access s).permitted s.mem = true) : DataGrants tailScan s := by
  apply DataGrants.of_fixed_operands _ _ _ scan_fixed
  intro op member a operand
  exact readable a (List.mem_filterMap.mpr ⟨op, member, operand⟩)


private theorem access_head (op : Op) (s : CPU) :
    op.accesses s = .fetch s.pc op.width :: (op.accesses s).drop 1 := by
  cases op with
  | core op =>
    cases op with
    | core op =>
      cases op with
      | core op => cases op <;> rfl
      | addImmediateWord => rfl
    | mul | sltu => rfl
  | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative => rfl

private theorem fixed_observations (ops : List Op) (regs : List Crypto.RISCV64.Reg)
    (closed : FixedOperands regs ops) (linear : ops.all Op.linear = true) (s t : CPU)
    (pc : s.pc = t.pc) (same : ∀ r ∈ regs, s.reg r = t.reg r) :
    observations ops s = observations ops t := by
  induction ops generalizing s t with
  | nil => rfl
  | cons op rest ih =>
    have opLinear : op.linear = true := (List.all_eq_true.mp linear) op (List.mem_cons_self ..)
    have restLinear : rest.all Op.linear = true := List.all_eq_true.mpr
      (fun i hit => List.all_eq_true.mp linear i (List.mem_cons_of_mem _ hit))
    have restClosed : FixedOperands regs rest :=
      ⟨fun i hit => closed.addressRegs i (List.mem_cons_of_mem _ hit),
       fun i hit => closed.keepsRegs i (List.mem_cons_of_mem _ hit)⟩
    have accesses : op.accesses s = op.accesses t := by
      rw [access_head op s, access_head op t, pc, op.data_accesses, op.data_accesses]
      cases h : op.memoryOperand with
      | none => rfl
      | some a =>
        have ar := closed.addressRegs op (List.mem_cons_self ..) a h
        simp only [Option.map_some, Option.toList_some, List.cons.injEq, true_and]
        simp [DataOperand.access, same a.base ar]
    have nextPc : (op.step s).pc = (op.step t).pc := by
      rw [op.linear_pc opLinear, op.linear_pc opLinear, pc]
    have nextRegs : ∀ r ∈ regs, (op.step s).reg r = (op.step t).reg r := by
      intro r member
      rw [op.keeps_register s r (closed.keepsRegs op (List.mem_cons_self ..) r member),
        op.keeps_register t r (closed.keepsRegs op (List.mem_cons_self ..) r member)]
      exact same r member
    simp only [observations, accesses, ih restClosed restLinear _ _ nextPc nextRegs]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem scan_observations (s t : CPU) (pc : s.pc = t.pc) (input : s.reg 9#5 = t.reg 9#5) :
    observations tailScan s = observations tailScan t := by
  apply fixed_observations tailScan [9#5] scan_fixed (by decide +kernel) s t pc
  intro r member
  simp only [List.mem_singleton] at member
  subst r
  exact input


theorem scan_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0x3c#64) (pcT : t.pc = base + 0x3c#64)
    (input : s.reg 9#5 = t.reg 9#5)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (dataS : DataGrants tailScan s) (dataT : DataGrants tailScan t) :
    ∃ events, events.length ≤ 100 ∧ Replay base s events (execute tailScan s) ∧
      Replay base t events (execute tailScan t) := by
  refine ⟨observations tailScan s, (by simp only [Crypto.AES128CTR.RISCV64.observations_length]; decide), scan_linked s pcS imageS entryS dataS, ?_⟩
  rw [scan_observations s t (pcS.trans pcT.symm) input]
  exact scan_linked t pcT imageT entryT dataT

#print axioms scan_linked
#print axioms scan_linked_ethlib
#print axioms scan_fixed
#print axioms scan_operands
#print axioms scan_grants
#print axioms scan_observations
#print axioms scan_paired

end Crypto.BlsG2Uncompress.RISCV64
