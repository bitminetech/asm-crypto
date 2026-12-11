import Proofs.X25519Invert.RISCV64BoundaryGrants

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid stackRegion stackRegion_valid stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)

def fullStack (s : CPU) : Region := stackRegion (s.reg 2#5) 240
def resultRegion (s : CPU) : Region := ⟨s.reg 11#5, 32⟩
def inputRegion (s : CPU) : Region := ⟨s.reg 10#5, 32⟩

structure EntryRegions (s : CPU) : Prop where
  available : 240 ≤ (s.reg 2#5).toNat
  aligned : (s.reg 2#5).toNat % 16 = 0
  inputValid : (inputRegion s).Valid
  outputValid : (resultRegion s).Valid
  inputAligned : (s.reg 10#5).toNat % 8 = 0
  outputAligned : (s.reg 11#5).toNat % 8 = 0
  inputSeparate : (fullStack s).Disjoint (inputRegion s)
  outputSeparate : (fullStack s).Disjoint (resultRegion s)
  inputOutputSeparate : (inputRegion s).Disjoint (resultRegion s)
  stackRead : ∀ p, (fullStack s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (fullStack s).Contains p → s.mem.canWrite p 1 = true
  inputRead : ∀ p, (inputRegion s).Contains p → s.mem.canRead p 1 = true
  outputWrite : ∀ p, (resultRegion s).Contains p → s.mem.canWrite p 1 = true

def entryHead (s : CPU) := execute initializeBody (execute save s)

theorem stack_slot (s : CPU) (offset bytes : Nat) (fits : offset ≤ 240) :
    (regionSlice (fullStack s) offset bytes).base = s.reg 2#5 - BitVec.ofNat 64 (240 - offset) :=
  congrArg Region.base (stackRegion_slice (s.reg 2#5) 240 offset bytes fits)

theorem on_stack (s : CPU) (r : EntryRegions s) (n : Nat) (fits : n < 240) :
    (fullStack s).Contains ((fullStack s).base + BitVec.ofNat 64 n) :=
  caller_region_contains_offset _ (stackRegion_valid _ _ r.available) n fits

theorem stack_read (s : CPU) (r : EntryRegions s) (off n : Nat) (fits : off + n ≤ 240) :
    s.mem.canRead ((fullStack s).base + BitVec.ofNat 64 off) n = true :=
  caller_region_read _ _ (stackRegion_valid _ _ r.available) r.stackRead off n fits

theorem stack_write (s : CPU) (r : EntryRegions s) (off n : Nat) (fits : off + n ≤ 240) :
    s.mem.canWrite ((fullStack s).base + BitVec.ofNat 64 off) n = true :=
  caller_region_write _ _ (stackRegion_valid _ _ r.available) r.stackWrite off n fits

theorem stack_outside (s : CPU) (r : EntryRegions s) (offset bytes : Nat) (covers : offset + bytes ≤ 240)
    (p : Addr) (outside : ¬(fullStack s).Contains p) :
    bytes ≤ (p - (regionSlice (fullStack s) offset bytes).base).toNat := by
  have valid := stackRegion_valid _ _ r.available
  exact caller_outside_delta _ (regionSlice_valid (fullStack s) offset bytes valid covers) p
    (fun contained => outside (regionSlice_inside (fullStack s) offset bytes valid covers p contained))

theorem local_base (s : CPU) : (fullStack s).base + 64#64 = s.reg 2#5 - 176#64 := stack_slot s 64 64 (by decide)

theorem saved_base (s : CPU) : s.reg 2#5 - 176#64 + 64#64 = (fullStack s).base + 128#64 := by
  rw [← local_base s, BitVec.add_assoc]
  rfl

theorem aligned_delta (p : Addr) (aligned : p.toNat % 8 = 0) (d : Addr) (multiple : d.toNat % 8 = 0) :
    (p + d).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : (8 : Nat) ∣ 2^64), Nat.add_mod, aligned, multiple]

theorem stack_aligned (s : CPU) (r : EntryRegions s) (n : Nat) :
    ((fullStack s).base + BitVec.ofNat 64 (8 * n)).toNat % 8 = 0 := by
  have sp : (s.reg 2#5).toNat % 8 = 0 := by have := r.aligned; omega
  have initial : (fullStack s).base.toNat % 8 = 0 := by
    change ((s.reg 2#5) - 240#64).toNat % 8 = 0
    rw [BitVec.sub_eq_add_neg]
    exact aligned_delta _ sp _ (by decide)
  apply aligned_delta _ initial
  rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : (8 : Nat) ∣ 2^64)]
  exact Nat.mul_mod_right 8 n

theorem entry_save_grants (s : CPU) (r : EntryRegions s) : DataGrants save s := by
  have slot (i : Nat) : (s.reg 2#5 - 176#64) + BitVec.ofNat 64 (64 + 8 * i) =
      (fullStack s).base + BitVec.ofNat 64 (128 + 8 * i) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 64 = 64#64 from rfl, saved_base,
      BitVec.add_assoc, ← show BitVec.ofNat 64 128 = 128#64 from rfl, ← BitVec.ofNat_add]
  apply save_grants
  · intro i hi
    rw [slot, show 128 + 8 * i = 8 * (16 + i) by omega]
    exact stack_aligned s r _
  · intro i hi
    rw [slot]
    exact stack_write s r _ _ (by omega)

theorem input_separation (s : CPU) (r : EntryRegions s) (i : Nat) (fits : i < 4) (j : Fin 8) :
    32 ≤ (((execute save s).reg 10#5 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val) - (execute save s).reg 2#5).toNat := by
  obtain ⟨_, sp, _, regs⟩ := saved_effect s
  rw [regs 10#5 (by decide), sp, BitVec.add_assoc, ← BitVec.ofNat_add, ← stack_slot s 64 32 (by decide)]
  apply stack_outside s r 64 32 (by decide)
  intro inside
  have cap : 8 * i + j.val < (inputRegion s).bytes := by change _ < 32; have := j.isLt; omega
  exact r.inputSeparate _ ⟨inside, caller_region_contains_offset _ r.inputValid _ cap⟩

theorem output_separation (s current : CPU) (r : EntryRegions s) (stack : current.reg 2#5 = s.reg 2#5 - 176#64)
    (dst : current.reg 9#5 = s.reg 11#5) (i : Nat) (fits : i < 4) (j : Fin 8) :
    32 ≤ ((current.reg 2#5 + BitVec.ofNat 64 (32 + 8 * i) + BitVec.ofNat 64 j.val) - current.reg 9#5).toNat := by
  rw [stack, dst]
  apply caller_outside_delta (resultRegion s) r.outputValid
  intro onResult
  apply r.outputSeparate _ ⟨?_, onResult⟩
  rw [← local_base s, BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 by rfl, ← BitVec.ofNat_add,
    BitVec.add_assoc, ← BitVec.ofNat_add]
  exact on_stack s r _ (by have := j.isLt; omega)

theorem entry_grants (s : CPU) (r : EntryRegions s) : StackGrants (entryHead s) := by
  let saved := execute save s
  let out := entryHead s
  obtain ⟨_, initialSP, initialMem, kept⟩ := saved_effect s
  obtain ⟨mem, sp, _, src, _, _⟩ := initialization_effect saved
  have address : out.reg 2#5 = (fullStack s).base + 64#64 := (sp.trans initialSP).trans (local_base s).symm
  have input : out.reg 19#5 = s.reg 10#5 := src.trans (kept _ (by decide))
  have accum : out.reg 2#5 + 32#64 = (fullStack s).base + 96#64 := by
    rw [address, BitVec.add_assoc]
    rfl
  have scratch : out.reg 2#5 - 64#64 = (fullStack s).base := by rw [address, BitVec.add_sub_cancel]
  have read (p : Addr) (n : Nat) (lease : s.mem.canRead p n = true) : out.mem.canRead p n = true := by
    change (execute initializeBody saved).mem.canRead p n = true
    rw [mem, initializationWrites]
    apply writeWords_canRead
    rw [show saved.mem = _ from initialMem]
    exact writeWords_canRead _ _ _ _ _ _ lease
  have write (p : Addr) (n : Nat) (lease : s.mem.canWrite p n = true) : out.mem.canWrite p n = true := by
    change (execute initializeBody saved).mem.canWrite p n = true
    rw [mem, initializationWrites, show saved.mem = _ from initialMem, writeWords_canWrite, writeWords_canWrite]
    exact lease
  change StackGrants out
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [address]
    exact stack_aligned s r 8
  · rw [address]
    exact read _ _ (stack_read s r 64 32 (by decide))
  · rw [address]
    exact write _ _ (stack_write s r 64 32 (by decide))
  · rw [input]
    exact r.inputAligned
  · rw [input]
    exact read _ _ (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      caller_region_read _ _ r.inputValid r.inputRead 0 32 (by change 32 ≤ 32; omega))
  · rw [accum]
    exact read _ _ (stack_read s r 96 32 (by decide))
  · rw [accum]
    exact write _ _ (stack_write s r 96 32 (by decide))
  · rw [scratch]
    have granted := stack_read s r 0 64 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at granted
    exact read _ _ granted
  · rw [scratch]
    have granted := stack_write s r 0 64 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at granted
    exact write _ _ granted

private def initMoves : List Op := [scalar (.add 9#5 0#5 11#5) 2, scalar (.add 19#5 0#5 10#5) 2]

private theorem init_moves_kept (s : CPU) :
    let out := execute initMoves s
    out.reg 2#5 = s.reg 2#5 ∧ out.mem = s.mem ∧ DataGrants initMoves s := by
  simp (config := {decide := true}) [initMoves, DataGrants, execute, scalar, Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg,
    Op.accesses, Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem initialize_grants (s : CPU) (r : EntryRegions s) : DataGrants initializeBody (execute save s) := by
  let before := execute save s
  let ready := execute initMoves before
  obtain ⟨_, sp, savedMem, _⟩ := saved_effect s
  obtain ⟨movedSP, movedMem, grants⟩ := init_moves_kept before
  have stack : ready.reg 2#5 = (fullStack s).base + 64#64 :=
    movedSP.trans (sp.trans (local_base s).symm)
  have address (i : Nat) : ready.reg 2#5 + BitVec.ofNat 64 (32 + 8 * i) =
      (fullStack s).base + BitVec.ofNat 64 (96 + 8 * i) := by
    rw [stack, BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add]
    congr 2 <;> omega
  have write (i : Nat) (bounded : i < 4) : ready.mem.canWrite (ready.reg 2#5 + BitVec.ofNat 64 (32 + 8 * i)) 8 = true := by
    rw [address, show ready.mem = before.mem from movedMem, show before.mem = _ from savedMem, writeWords_canWrite]
    exact stack_write s r _ _ (by omega)
  have align (i : Nat) (_ : i < 4) : (ready.reg 2#5 + BitVec.ofNat 64 (32 + 8 * i)).toNat % 8 = 0 := by
    rw [address, show 96 + 8 * i = 8 * (12 + i) by omega]
    exact stack_aligned s r _
  have shape : initializeBody = initMoves ++ setAccumulator := by decide +kernel
  rw [shape]
  rw [dataGrants_append]
  change DataGrants initMoves before ∧ DataGrants setAccumulator ready
  exact ⟨grants, accumulator_grants ready align write⟩

theorem LinkedReplay.canWrite_eq {base : Addr} {s out : CPU} {events : List (List Access)}
    (path : LinkedReplay base s events out) (p : Addr) (n : Nat) : out.mem.canWrite p n = s.mem.canWrite p n := by
  induction path with
  | nil => rfl
  | @step s out r op events fetched granted next ih =>
    exact ih.trans (Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s) (fun p => p.w && !p.x) p n)

end Crypto.X25519.Invert.RISCV64
