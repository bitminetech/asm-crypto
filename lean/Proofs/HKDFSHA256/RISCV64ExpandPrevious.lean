import Proofs.HKDFSHA256.RISCV64ExpandHeader
import Proofs.HKDFSHA256.GraftMemory

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64 Crypto.Baseline Crypto.Reference
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.HMACSHA256.RISCV64 (routineAddress ProgramExecution runOps runOpsEvents)

set_option maxRecDepth 8192
set_option maxHeartbeats 6200000

theorem write_subrange {m : Arm64.Memory} {p : Addr} {total off size : Nat}
    (grant : m.canWrite p total = true) (within : off + size ≤ total) :
    m.canWrite (p + BitVec.ofNat 64 off) size = true := by
  apply (Crypto.ARM64.Imported.allPerm_true_iff m (fun p => p.w && !p.x) _ _).mpr
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (Crypto.ARM64.Imported.allPerm_true_iff m (fun p => p.w && !p.x) _ _).mp grant (off + j) (by omega)

def previousState (s : CPU) (dest : Addr) : CPU :=
  let source := s.reg 2#5 + 64#64
  let out := (s.write (writeWords s.mem dest (graftWords s.mem source) 4)).put 5 (graftWords s.mem source 3)
  (out.put 29 (s.reg 19#5 + 32#64)).advance 28

theorem previous_effect (s : CPU) (dest : Region) (valid : dest.Valid) (size : dest.bytes = 32)
    (address : dest.base = s.reg 19#5 + 96#64)
    (apart : ∀ i : Fin 32, ¬ dest.Contains (s.reg 2#5 + 64#64 + BitVec.ofNat 64 i.val)) :
    runOps previousCode s = previousState s dest.base := by
  let src := s.reg 2#5 + 64#64
  let orig := s.mem
  let words := graftWords orig src
  let step (n : Nat) := writeWords orig dest.base words n
  have read1 : (step 1).read64 (s.reg 2#5 + 72#64) = words 1 := by
    have h := graft_read orig src dest valid size apart (n := 1) (by decide) 1 (by decide)
    simpa only [src, BitVec.add_assoc] using h
  have read2 : (step 2).read64 (s.reg 2#5 + 80#64) = words 2 := by
    have h := graft_read orig src dest valid size apart (n := 2) (by decide) 2 (by decide)
    simpa only [src, BitVec.add_assoc] using h
  have read3 : (step 3).read64 (s.reg 2#5 + 88#64) = words 3 := by
    have h := graft_read orig src dest valid size apart (n := 3) (by decide) 3 (by decide)
    simpa only [src, BitVec.add_assoc] using h
  have write1 : orig.write64 (s.reg 19#5 + 96#64) (orig.read64 (s.reg 2#5 + 64#64)) = step 1 := by
    unfold step words graftWords
    simp only [writeWords, address, Nat.mul_zero, BitVec.add_zero]
    rfl
  have write2 : (step 1).write64 (s.reg 19#5 + 104#64) (words 1) = step 2 := by
    change _ = (step 1).write64 (dest.base + 8#64) (words 1)
    rw [address, BitVec.add_assoc]
    rfl
  have write3 : (step 2).write64 (s.reg 19#5 + 112#64) (words 2) = step 3 := by
    change _ = (step 2).write64 (dest.base + 16#64) (words 2)
    rw [address, BitVec.add_assoc]
    rfl
  have write4 : (step 3).write64 (s.reg 19#5 + 120#64) (words 3) = step 4 := by
    change _ = (step 3).write64 (dest.base + 24#64) (words 3)
    rw [address, BitVec.add_assoc]
    rfl
  simp (config := {decide := true}) only [previousCode, runOps, List.foldl_cons, List.foldl_nil,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Width.load, Width.store,
    reg_advance, reg_put, reg_write, memory_advance, memory_put, if_true, if_false]
  simp only [CPU.put, CPU.advance, CPU.write, Vector.set_set, BitVec.add_assoc]
  have w1 : s.mem.write64 (s.reg 19 + 96) (s.mem.read64 (s.reg 2 + 64)) = step 1 := write1
  have r1 : (step 1).read64 (s.reg 2 + 72) = words 1 := read1
  have r2 : (step 2).read64 (s.reg 2 + 80) = words 2 := read2
  have r3 : (step 3).read64 (s.reg 2 + 88) = words 3 := read3
  have w2 : (step 1).write64 (s.reg 19 + 104) (words 1) = step 2 := write2
  have w3 : (step 2).write64 (s.reg 19 + 112) (words 2) = step 3 := write3
  have w4 : (step 3).write64 (s.reg 19 + 120) (words 3) = step 4 := write4
  rw [w1, r1, w2, r2, w3, r3, w4]
  rfl

theorem ExpandCall.copy_previous {base s b prk info length head ready events iteration tagEvents}
    (c : ExpandCall base s b prk info length) (room : ExpandRoom b info length)
    (prior : ProgramExecution base s events ready) (inv : LoopInvariant base b s head prk info length iteration)
    (header : HeaderState base b head ready info iteration tagEvents) (later : iteration ≠ 0) :
    ∃ out obs, ProgramExecution base ready obs out ∧ obs.length = 9 ∧
      out.pc = routineAddress base expand + 0x126#64 ∧
      (∀ r : Reg, r ≠ 5 → r ≠ 29 → out.reg r = ready.reg r) ∧
      out.reg 29#5 = b.scratch.base + 32#64 ∧
      (∀ i : Fin 32, out.mem.read8 (b.scratch.base + 96#64 + BitVec.ofNat 64 i.val) =
        ready.mem.read8 (localStack s + 64#64 + BitVec.ofNat 64 i.val)) ∧
      MemoryFrame (regionSlice b.scratch 96 32).Contains ready.mem out.mem ∧
      obs = runOpsEvents previousCode ready ∧
      out = previousState ready (b.scratch.base + 96#64) := by
  let dest := regionSlice b.scratch 96 32
  let out := previousState ready dest.base
  have capacity : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  have destValid : dest.Valid := regionSlice_valid _ _ _ c.valid.scratch (by omega)
  have destInside (p : Addr) : dest.Contains p → b.scratch.Contains p :=
    regionSlice_inside _ _ _ c.valid.scratch (by omega) p
  have sp : ready.reg 2#5 = localStack s :=
    (header.kept _ (by decide) (by decide) (by decide)).trans inv.sp
  have scratch : ready.reg 19#5 = b.scratch.base :=
    (header.kept _ (by decide) (by decide) (by decide)).trans inv.scratch
  have apart (i : Fin 32) : ¬ dest.Contains (ready.reg 2#5 + 64#64 + BitVec.ofNat 64 i.val) := by
    intro h
    apply c.valid.stackScratch _ ⟨?_, destInside _ h⟩
    rw [sp, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.local_contains (64 + i.val) (by have := i.isLt; omega)
  have address : dest.base = ready.reg 19#5 + 96#64 := by rw [scratch]; rfl
  have effect := previous_effect ready dest destValid rfl address apart
  have pc : ready.pc = routineAddress base expand + 0x10a#64 := by simpa only [later, if_false] using header.pc
  have infoRead := (prior.permissions _ _).2 (c.local_grants 0 96 (by decide)).1
  have scratchWrite : ready.mem.canWrite b.scratch.base 128 = true := by
    have allowed := (prior.permissions _ _).1 |>.trans c.scratchWrite
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using write_subrange (off := 0) (size := 128) allowed (by omega)
  have run := previous_fetched base ready pc (c.code.preserved prior) (sp.symm ▸ c.local_alignment)
    (scratch.symm ▸ c.scratchAligned) (by change Arm64.Memory.canRead ready.mem (ready.reg 2#5) 96 = true; rw [sp]; simpa only [BitVec.add_zero] using infoRead)
    (by change Arm64.Memory.canWrite ready.mem (ready.reg 19#5) 128 = true; rw [scratch]; exact scratchWrite)
  rw [effect] at run
  have endPC : out.pc = routineAddress base expand + 0x126#64 := by
    change ready.pc + 28#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  refine ⟨out, _, run, rfl, endPC, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro r no5 no29
    by_cases zero : r = 0
    · subst r
      rw [reg_zero, reg_zero]
    · simp only [out, previousState, reg_advance, reg_put, reg_write, if_neg zero, if_neg no5, if_neg no29]
  · simp (config := {decide := true}) only [out, previousState, reg_advance, reg_put, if_true, if_false, scratch]
  · intro i
    have h := graft_byte ready.mem (ready.reg 2#5 + 64#64) dest.base i
    change (writeWords ready.mem (b.scratch.base + 96#64)
      (graftWords ready.mem (ready.reg 2#5 + 64#64)) 4).read8 _ = _
    rw [sp] at h ⊢
    exact h
  · exact graft_frame _ _ _ destValid rfl (by decide)

end Crypto.HKDFSHA256.RISCV64
