import Proofs.BlsFinalExponentiation.RISCVBoundary

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (observations runDecoded run_append)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sized_phase_grants sized_phase_public)
open Crypto.BlsFp2Add.RISCV64 (no_windows)
open Crypto.Poly1305.RISCV64 (savedBase)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFp12Frobenius.RISCV64 (Observation)

variable {base : Addr}

def entryTrace (s : CPU) := trace allocate s ++ trace spill (runDecoded allocate s)

theorem allocated (s : CPU) :
    (runDecoded allocate s).pc = s.pc + 2#64 ∧ (runDecoded allocate s).reg 2#5 = savedBase s ∧
    (runDecoded allocate s).mem = s.mem :=
  ⟨(BlsFp2NegStandard.RISCV64.after_allocate s).1,(BlsFp2NegStandard.RISCV64.after_allocate s).2,rfl⟩

theorem Invocation.saveAligned (c : Invocation base) : (savedBase c.cpu).toNat % 8 = 0 :=
  Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 8 ∣ 16)
    (Nat.dvd_of_mod_eq_zero (stack_align (n := 112) c.entry.stackAligned (by decide))))

theorem Invocation.enter (c : Invocation base) : Path c.start c.ambient c.cpu (entryTrace c.cpu) (saved c.cpu) := by
  let s := runDecoded allocate c.cpu
  obtain ⟨pc,sp,mem⟩ := allocated c.cpu
  have phase : SizedWindows 112 [] [2] s := by
    refine ⟨by simp,?_⟩
    intro r hr off aligned fit
    have only : r = 2#5 := by simpa using hr
    subst r
    unfold s
    rw [sp,mem]
    exact write_window (s := c.cpu) c.saveValid
      (fun p hit => c.entry.writeExclusive p (.inl (c.save_inside p hit))) c.saveAligned off aligned fit
  have startPC : c.cpu.pc = c.start.pc + BitVec.ofNat 64 0 := by simpa using c.entry.pc
  have nextPC : s.pc = c.start.pc + BitVec.ofNat 64 2 := pc.trans (congrArg (· + 2#64) c.entry.pc)
  have a := c.entry.placed.part (a := c.ambient) wrapper_checks.1 startPC (no_windows wrapper_windows.1)
  have m : Placed c.start s.mem := by unfold s; rw [mem]; exact c.entry.placed
  have b := m.part (a := c.ambient) wrapper_checks.2.1 nextPC (sized_phase_grants phase wrapper_windows.2.1)
  rw [saved,show prologue = allocate ++ spill by decide +kernel,run_append]
  exact a.append b

theorem entry_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    entryTrace s = entryTrace t := by
  have sa := allocated s
  have ta := allocated t
  have a := sized_phase_public wrapper_windows.1 public_checks.1 pc (by intro r h; cases h)
  have b := sized_phase_public (s := runDecoded allocate s) (t := runDecoded allocate t)
    wrapper_windows.2.1 public_checks.2.1 (by rw [sa.1,ta.1,pc]) (by
      intro r h
      have only : r = 2#5 := by change r ∈ ([2] : List Crypto.RISCV64.Reg) at h; simpa using h
      subst r
      rw [sa.2.1,ta.2.1,savedBase,savedBase,sp])
  rw [entryTrace,entryTrace,trace,trace,trace,trace,a,b]

theorem Invocation.header (c : Invocation base) (i : Nat) (hi : i < 8) :
    (buffers c.cpu c.size).work.Contains (c.cpu.reg 11#5 + BitVec.ofNat 64 i) :=
  caller_region_contains_offset _ c.entry.valid.scratch i (lt_of_lt_of_le hi c.entry.valid.header)

theorem Invocation.headerValue (c : Invocation base) :
    (saved c.cpu).mem.read64 (saved c.cpu |>.reg 11#5) = BitVec.ofNat 64 c.size := by
  rw [saved_reg _ _ (by decide), ← c.entry.extent]
  exact read64_eq_of_cells _ (fun i => c.outside _ (fun h =>
    c.entry.stackWork _ ⟨c.save_inside _ h,c.header i.val i.isLt⟩))

theorem Invocation.headerWindow (c : Invocation base) : SizedWindows 8 [11] [] (saved c.cpu) := by
  refine ⟨?_,by simp⟩
  intro r hr off aligned room
  have only : r = 11#5 := by simpa using hr
  subst r
  rw [saved_reg _ _ (by decide)]
  exact read_window (s := saved c.cpu) c.entry.valid.scratch
    (fun p hit => c.enter.read p (c.entry.readExclusive p (.inr (.inr hit)))) c.entry.valid.workAligned
    off aligned (room.trans c.entry.valid.header)

theorem Invocation.savedPlaced (c : Invocation base) : Placed c.start (saved c.cpu).mem :=
  c.entry.placed.keep (fun p hit => c.outside p (fun w =>
    (c.entry.separated p (.inl (c.save_inside p w))).2 hit)) c.enter.permissions

end Crypto.BlsFinalExponentiation.RISCV64
