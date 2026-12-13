import Proofs.Poly1305.RISCV64TraceFlow
import Proofs.KzgShiftVals.RISCVSeed
import Proofs.KzgShiftVals.RISCVLinked
import Proofs.KzgShiftVals.RISCVFrame

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Access Reg Width pc_advance reg_advance)
open Crypto.Poly1305.RISCV64 (Op Replay CodeGrants loaded DataGrants dataGrants_append fragment_replay execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.Kzg.ShiftVals.RISCV64.Frame (phase_grants prologue_split reserve reserve_effect reserve_stack
  frameBase saveStores)
open Crypto.Kzg.FrFromU64.RISCV64 (saved)
open Crypto.Kzg.ShiftVals.RISCV64.Frame (framed frame_enter)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows)
open Crypto.HMACSHA256 (stackRegion_valid stackRegion_slice stackRegion_aligned regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_write caller_region_read)
open Crypto.BlsG1Neg.RISCV64 (copyIterations copy_word_effect)

def preludeOps : List Op := enter ++ locateOne

def localFrame (s : CPU) : Region := ⟨(localPower s).base, 176⟩

theorem stack_valid {base : Addr} (c : Invocation base) : (stackArea c.cpu).Valid :=
  stackRegion_valid _ _ c.stackRoom

theorem frame_slice (s : CPU) : regionSlice (stackArea s) 80 176 = localFrame s :=
  stackRegion_slice _ _ _ _ (by decide)

theorem frame_valid {base : Addr} (c : Invocation base) : (localFrame c.cpu).Valid := by
  rw [← frame_slice]
  exact regionSlice_valid _ _ _ (stack_valid c) (by change 80 + 176 ≤ 256; decide)

theorem frame_inside {base : Addr} (c : Invocation base) (p : Addr) (inside : (localFrame c.cpu).Contains p) :
    (stackArea c.cpu).Contains p := by
  rw [← frame_slice] at inside
  exact regionSlice_inside _ _ _ (stack_valid c) (by change 80 + 176 ≤ 256; decide) p inside

theorem power_slice (s : CPU) : regionSlice (stackArea s) 80 32 = localPower s :=
  stackRegion_slice _ _ _ _ (by decide)

theorem power_valid {base : Addr} (c : Invocation base) : (localPower c.cpu).Valid := by
  rw [← power_slice]
  exact regionSlice_valid _ _ _ (stack_valid c) (by change 80 + 32 ≤ 256; decide)

theorem power_inside {base : Addr} (c : Invocation base) (p : Addr) (inside : (localPower c.cpu).Contains p) :
    (stackArea c.cpu).Contains p := by
  rw [← power_slice] at inside
  exact regionSlice_inside _ _ _ (stack_valid c) (by change 80 + 32 ≤ 256; decide) p inside

theorem aligned_frame {base : Addr} (c : Invocation base) : (localPower c.cpu).base.toNat % 16 = 0 :=
  stackRegion_aligned _ 176 c.stackAlign (by decide) (Nat.le_trans (by decide : 176 ≤ 256) c.stackRoom)

private theorem aligned_addr (p : Addr) (offset : Nat) (baseAlign : p.toNat % 8 = 0)
    (align : offset % 8 = 0) : (p + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
  rw [Nat.add_mod, baseAlign]
  simpa only [Nat.zero_add, Nat.mod_mod, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)] using align

theorem read_window (s : CPU) (r : Region) (extent : r.Valid) (aligned : r.base.toNat % 8 = 0)
    (can : ∀ p, r.Contains p → s.mem.canRead p 1 = true)
    (offset : Nat) (onWord : offset % 8 = 0) (fits : offset + 8 ≤ r.bytes) :
    (Access.read (r.base + BitVec.ofNat 64 offset) .double).permitted s.mem = true := by
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  exact ⟨aligned_addr _ _ aligned onWord, caller_region_read _ _ extent can _ _ fits⟩

theorem write_window (s : CPU) (r : Region) (extent : r.Valid) (aligned : r.base.toNat % 8 = 0)
    (can : ∀ p, r.Contains p → s.mem.canWrite p 1 = true)
    (offset : Nat) (onWord : offset % 8 = 0) (fits : offset + 8 ≤ r.bytes) :
    (Access.write (r.base + BitVec.ofNat 64 offset) .double).permitted s.mem = true := by
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  exact ⟨aligned_addr _ _ aligned onWord, caller_region_write _ _ extent can _ _ fits⟩

private theorem prefix_grants {base : Addr} (c : Invocation base) : DataGrants preludeOps c.cpu := by
  have stack8 : (localPower c.cpu).base.toNat % 8 = 0 := by have := aligned_frame c; omega
  have windows : SizedWindows 176 [] [2#5] (reserve c.cpu) := by
    refine ⟨by simp, ?_⟩
    intro r member off aligned fits
    have sp : r = 2#5 := by simpa using member
    subst r
    rw [reserve_stack]
    exact write_window c.cpu (localFrame c.cpu) (frame_valid c) stack8
      (fun p inFrame => c.stackWrite p (frame_inside c p inFrame)) off aligned fits
  have savedData := phase_grants (ops := saveStores saved.zipIdx) windows (by decide +kernel)
  have allocation := reserve_effect c.cpu
  have prologueData : DataGrants shiftPrologue c.cpu := by
    rw [prologue_split, dataGrants_append]
    refine ⟨⟨rfl, trivial⟩, ?_⟩
    change DataGrants (saveStores saved.zipIdx) ((scalar (.addi 2 2 (-176#64)) 2).step c.cpu)
    exact allocation.symm ▸ savedData
  have shape : preludeOps = shiftPrologue ++
      ([move 9 10, scalar (.load .double 18 11 0) 4, move 19 12] ++ locateOne) := rfl
  rw [shape, dataGrants_append]
  refine ⟨prologueData, rfl, ?_, rfl, rfl, rfl, rfl, rfl, trivial⟩
  rw [frame_enter]
  have granted := read_window c.cpu (countArea c.cpu) c.countValid c.countAlign c.countRead
    0 (by decide) (by change 8 ≤ 8; decide)
  have form : (move 9 10).step (framed c.cpu) =
      (((framed c.cpu).put 9#5 ((framed c.cpu).reg 10#5)).advance 2) := by
    simp [move, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step]
    rw [show (framed c.cpu).reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero _, BitVec.zero_add]
    rfl
  change (List.drop 1 ((scalar (.load .double 18 11 0) 4).accesses
    ((move 9 10).step (framed c.cpu)))).all
      (fun access => access.permitted ((move 9 10).step (framed c.cpu)).mem) = true
  rw [form]
  simp only [scalar, Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, List.drop_succ_cons,
    List.drop_zero, List.all_cons, List.all_nil, Bool.and_true]
  have addr : (framed c.cpu).reg 11#5 = (countArea c.cpu).base := by
    change (c.cpu.put 2#5 (frameBase c.cpu)).reg 11#5 = c.cpu.reg 11#5
    simp (config := { decide := true }) only [Crypto.RISCV64.reg_put, if_false]
  simp (config := { decide := true }) only [reg_advance, Crypto.RISCV64.reg_put, if_false]
  change (Access.read ((framed c.cpu).reg 11#5 + 0#64) .double).permitted (framed c.cpu).mem = true
  rw [addr]
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true] at granted ⊢
  refine ⟨granted.1, ?_⟩
  change (framed c.cpu).mem.canRead ((countArea c.cpu).base + 0#64) 8 = true
  rw [show (framed c.cpu).mem = Frame.frameMemory c.cpu from rfl, Frame.frame_words]
  exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ granted.2

theorem prefix_replay {base : Addr} (c : Invocation base) :
    ∃ trace, Replay riscvInstructions base c.cpu preludeOps trace (located (entered c.cpu)) := by
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa only [BitVec.add_zero] using c.pc
  obtain ⟨trace, path⟩ := fragment_replay fragments_checked.1 pc (c.images .shift) (c.code_rights .shift) (prefix_grants c)
  have exactState : execute preludeOps c.cpu = located (entered c.cpu) := by
    rw [preludeOps, execute_append, enter_effect]
    rfl
  exact ⟨trace, exactState ▸ path⟩

theorem copy_replay {base : Addr} {off : Nat}
    (decoded : Crypto.Poly1305.RISCV64.checkFragment riscvInstructions off copyWord = true)
    (n : Nat) (s : CPU)
    (count : s.reg 7#5 = BitVec.ofNat 64 n) (fits : n < 2 ^ 64)
    (pc : s.pc = base + BitVec.ofNat 64 off) (code : loaded riscvInstructions base s)
    (rights : CodeGrants riscvInstructions base s) (data : DataGrants (copyIterations n) s) :
    ∃ events, Replay riscvInstructions base s (copyIterations n) events (execute (copyIterations n) s) := by
  induction n generalizing s with
  | zero => exact ⟨[], .nil s⟩
  | succ n ih =>
    rw [copyIterations, dataGrants_append] at data
    obtain ⟨first, path⟩ := fragment_replay decoded pc code rights data.1
    by_cases last : n = 0
    · subst n
      exact ⟨first, by simpa only [copyIterations, List.append_nil] using path⟩
    · let next := execute copyWord s
      have fields := copy_word_effect s
      have nextCount : next.reg 7#5 = BitVec.ofNat 64 n := by
        rw [show next.reg 7#5 = _ from fields.2.2.2.1, count, BitVec.ofNat_add]
        exact BitVec.add_sub_cancel _ _
      have branch : s.reg 7#5 ≠ 1#64 := by
        intro one
        have v := congrArg BitVec.toNat (count.symm.trans one)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at v
        exact last (by omega)
      have nextPC : next.pc = base + BitVec.ofNat 64 off :=
        (show next.pc = _ from fields.2.2.2.2).trans (by rw [if_neg branch, pc])
      obtain ⟨nextCode, nextGrants⟩ := path.keeps_code code rights
      obtain ⟨rest, later⟩ := ih next nextCount (by omega) nextPC nextCode nextGrants data.2
      exact ⟨first ++ rest, by simpa only [copyIterations, execute_append] using path.append later⟩

theorem seed_replay {base : Addr} (n : Nat) (s : CPU)
    (count : s.reg 7#5 = BitVec.ofNat 64 n) (fits : n < 2 ^ 64)
    (pc : s.pc = base + BitVec.ofNat 64 0x30) (code : loaded riscvInstructions base s)
    (rights : CodeGrants riscvInstructions base s) (data : DataGrants (copyIterations n) s) :
    ∃ events, Replay riscvInstructions base s (copyIterations n) events (execute (copyIterations n) s) :=
  copy_replay fragments_checked.2.1 n s count fits pc code rights data

end Crypto.Kzg.ShiftVals.RISCV64
