import Proofs.Ed25519Verify.RISCV64Dispatch

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Instruction Branch)
open Crypto.RISCV64.SailPort hiding scalar
open Crypto.Poly1305.RISCV64 (Op decodeChunk execute scalar dataEvents)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace observePolyCode
  decodeNative NativeOp)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)

def keyBranch := scalar (.branch .eq 10 0 6#64) 2

def keyGateCode (ok : Bool) : List Op :=
  if ok then [keyBranch] else
    [keyBranch, scalar (.addi 10 0 5#64) 2, scalar (.jump 346#64) 2]

def keyGate (s : CPU) := execute (keyGateCode (s.reg 10#5 == 0#64)) s

theorem keyBranch_effect (s : CPU) :
    let t := keyBranch.step s
    t.pc = s.pc + (if s.reg 10#5 = 0#64 then 6#64 else 2#64) ∧
      t.mem = s.mem ∧ t.regs = s.regs := by
  simp [keyBranch, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Branch.taken,
    show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s, CPU.advance]
  split <;> simp_all

theorem keyGate_effect (s : CPU) :
    (keyGate s).pc = s.pc + (if s.reg 10#5 = 0#64 then 6#64 else 350#64) ∧
      (keyGate s).mem = s.mem ∧ (keyGate s).reg 2 = s.reg 2 ∧
      (keyGate s).reg 10 = (if s.reg 10#5 = 0#64 then 0#64 else 5#64) := by
  let t := keyBranch.step s
  obtain ⟨pc, mem, regs⟩ := keyBranch_effect s
  have keep (r : Crypto.RISCV64.Reg) : t.reg r = s.reg r := by
    change t.regs = s.regs at regs
    simp only [CPU.reg, regs]
  by_cases accepted : s.reg 10#5 = 0#64
  · have test : (s.reg 10#5 == 0#64) = true := beq_iff_eq.mpr accepted
    unfold keyGate
    rw [test]
    change t.pc = _ ∧ t.mem = _ ∧ t.reg 2 = _ ∧ t.reg 10 = _
    exact ⟨by simpa only [if_pos accepted] using pc, mem, keep 2, by simpa only [if_pos accepted] using (keep 10).trans accepted⟩
  · have test : (s.reg 10#5 == 0#64) = false := by
      cases edge : (s.reg 10#5 == 0#64) with
      | false => rfl
      | true => exact False.elim (accepted (beq_iff_eq.mp edge))
    unfold keyGate
    rw [test]
    change (((t.advance 2).put 10 5).advance 346).pc = _
      ∧ t.mem = s.mem ∧ ((t.advance 2).put 10 5).reg 2 = s.reg 2
      ∧ ((t.advance 2).put 10 5).reg 10 = _
    simp only [if_neg accepted] at pc ⊢
    have pc' : t.pc = s.pc + 2#64 := pc
    refine ⟨?_, mem, ?_, ?_⟩
    · change t.pc + 2#64 + 346#64 = _
      rw [pc']
      bv_omega
    · simpa (config := {decide := true}) [CPU.reg, CPU.put, CPU.advance] using keep 2
    · simp (config := {decide := true}) [CPU.reg, CPU.put, CPU.advance]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem keyGate_replay {scope : BorrowScope} {base : Addr} {s : CPU}
    (text : CallerText image base extent s) (pc : s.pc = base + 72#64)
    (even : s.pc.toNat % 2 = 0) (permissions : ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s (observePolyCode (keyGateCode (s.reg 10#5 == 0#64)) s) (keyGate s) := by
  have branch : BorrowedSailTrace scope.protected s (observePolyCode [keyBranch] s) (keyBranch.step s) := by
    apply segment (start := 21) (count := 1) [keyBranch] text pc even
    · decide +kernel
    · unfold ChunkPacked; decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact permissions
    · intro event present
      have noData : dataEvents [keyBranch] s = [] := rfl
      rw [noData] at present
      contradiction
  unfold keyGate
  by_cases zero : s.reg 10#5 = 0#64
  · rw [beq_iff_eq.mpr zero]
    exact branch
  · have test : (s.reg 10#5 == 0#64) = false := by
      cases edge : (s.reg 10#5 == 0#64) with
      | false => rfl
      | true => exact False.elim (zero (beq_iff_eq.mp edge))
    rw [test]
    let t := keyBranch.step s
    obtain ⟨jump, mem, _⟩ := keyBranch_effect s
    have pcT : t.pc = base + 74#64 := by
      change t.pc = s.pc + (if s.reg 10#5 = 0#64 then 6#64 else 2#64) at jump
      rw [jump, if_neg zero, pc, BitVec.add_assoc]
      rfl
    have evenT : t.pc.toNat % 2 = 0 := by
      have step : t.pc = s.pc + 2#64 := by simpa only [if_neg zero] using jump
      rw [step, BitVec.toNat_add]
      change (s.pc.toNat + 2) % (2^64) % 2 = 0
      omega
    have textT : CallerText image base extent t := by
      refine ⟨?_, text.ram, ?_, text.length⟩
      · simpa only [Crypto.Poly1305.RISCV64.loaded, show t.mem = s.mem from mem] using text.loaded
      · exact mem.symm ▸ text.exec
    let tail := [scalar (.addi 10 0 5#64) 2, scalar (.jump 346#64) 2]
    have back : BorrowedSailTrace scope.protected t (observePolyCode tail t) (execute tail t) := by
      apply segment (start := 22) (count := 2) tail textT pcT evenT
      · decide +kernel
      · unfold ChunkPacked; decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · exact mem.symm ▸ permissions
      · intro event present
        have noData : dataEvents tail t = [] := rfl
        rw [noData] at present
        contradiction
    exact branch.append back

end Crypto.Ed25519.Verify.RISCV64
