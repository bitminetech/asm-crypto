import Proofs.HKDFSHA256.RISCV64ExpandSeedCode
import Proofs.HKDFSHA256.RISCV64ExpandInfo
import Proofs.HKDFSHA256.SeedMemory

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64 Crypto.Reference Crypto.Baseline EthLib.Cryptography.Hash
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid)
open Crypto.HMACSHA256.RISCV64 (routineAddress ProgramExecution enteredFrame runOpsEvents
  read_of_grant write_of_grant setPC setPC_mem setPC_reg)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

open Crypto.HMACSHA256.RISCV64 (PreservesPointers)

structure LoopInvariant (base : Addr) (b : ExpandBuffers) (s head : CPU)
    (prk info : ByteList) (length iteration : Nat) : Prop where
  pc : head.pc = routineAddress base expand + 0xd2#64
  sp : head.reg 2#5 = localStack s
  scratch : head.reg 19#5 = b.scratch.base
  output : head.reg 20#5 = b.output.base
  lengthValue : head.reg 21#5 = BitVec.ofNat 64 length
  counter : head.reg 22#5 = BitVec.ofNat 64 (iteration + 1)
  infoLength : head.reg 23#5 = BitVec.ofNat 64 info.bytes.size
  produced : head.reg 24#5 = BitVec.ofNat 64 (32 * iteration)
  outputPtr : head.reg 25#5 = b.output.base + 24#64
  ipad : head.reg 26#5 = 0x3636363636363636#64
  infoAt : ∀ i : Fin info.bytes.size, head.mem.read8 (b.scratch.base + 128#64 + BitVec.ofNat 64 i.val) =
    info.bytes[i.val]!.toBitVec
  keyAt : ∀ i : Fin 64, head.mem.read8 (localStack s + BitVec.ofNat 64 i.val) = (hmacKey prk)[i.val].toBitVec
  previousAt : ∀ i : Fin (Hkdf.block prk.bytes info.bytes iteration).size,
    head.mem.read8 (localStack s + 64#64 + BitVec.ofNat 64 i.val) =
      (Hkdf.block prk.bytes info.bytes iteration)[i.val]!.toBitVec
  scratchInner : ∀ prev, iteration = prev + 1 →
    EncodedByteList head.mem (b.scratch.base + 8#64) (hkdfBlockInner prk info prev b.scratch.bytes)
  innerSize : head.mem.read64 (b.scratch.base + 8#64) = BitVec.ofNat 64 (b.scratch.bytes - 8)
  outputSize : head.mem.read64 b.output.base = BitVec.ofNat 64 b.output.bytes
  outputOffset : head.mem.read64 (b.output.base + 8#64) = 24#64
  outputCount : head.mem.read64 (b.output.base + 16#64) = BitVec.ofNat 64 length
  outputAt : ∀ i : Fin (hkdfPrefix prk.bytes info.bytes length iteration).size,
    head.mem.read8 (b.output.base + 24#64 + BitVec.ofNat 64 i.val) =
      (hkdfPrefix prk.bytes info.bytes length iteration)[i.val]!.toBitVec
  spills : ∀ p, (savedFrame s).Contains p → head.mem.cells p = (enteredFrame .hkdfExpand s).mem.cells p
  frame : ∀ p, ¬ b.stack.Contains p → ¬ (expandScratchWritten b info).Contains p →
    ¬ (expandOutputWritten b length).Contains p → head.mem.cells p = s.mem.cells p
  platform : PreservesPointers s head
  zeroFrame : length = 0 → ∀ p, ¬ b.stack.Contains p →
    ¬ (regionSlice b.scratch 8 8).Contains p → ¬ (regionSlice b.scratch 128 info.bytes.size).Contains p →
    ¬ (expandOutputWritten b length).Contains p → head.mem.cells p = s.mem.cells p

theorem ExpandCall.local_contains {base s b prk info length} (c : ExpandCall base s b prk info length)
    (off : Nat) (within : off < 208) : b.stack.Contains (localStack s + BitVec.ofNat 64 off) := by
  have slice := c.local_region 0 208
  have addr : (regionSlice b.stack 720 208).base = localStack s := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using congrArg Region.base slice
  have size : b.stack.bytes = 928 := congrArg Region.bytes c.stack_eq
  rw [← addr]
  exact c.stack_slice_inside 720 208 (by decide) _
    (caller_region_contains_offset _ (regionSlice_valid _ _ _ c.valid.stack (by omega)) off within)

theorem ExpandCall.seed_loop {base s b prk info length ready events} (c : ExpandCall base s b prk info length)
    (room : ExpandRoom b info length) (prior : ProgramExecution base s events ready)
    (state : InfoResult base b s ready prk info length) :
    ∃ out obs, ProgramExecution base ready obs out ∧ obs.length = 17 ∧
      LoopInvariant base b s out prk info length 0 ∧
      obs = runOpsEvents seedHeaderCode ready ++ runOpsEvents seedRegisterCode (seedHeaderState ready) := by
  let header := seedHeaderState ready
  let out := seedRegisterState header
  have scratchSize : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  have outputSize : 24 + length ≤ b.output.bytes := room.output
  have unchanged : MemoryFrame
      (fun p => b.stack.Contains p ∨ (regionSlice b.scratch 128 info.bytes.size).Contains p) s.mem ready.mem :=
    fun p off => state.frame p (fun h => off (.inl h)) (fun h => off (.inr h))
  obtain ⟨capacity, seeded⟩ := seed_header_memory c.valid c.data room unchanged
  have scratchRead : (Access.read (ready.reg 19#5) .double).permitted ready.mem = true := by
    rw [state.scratch]
    simpa only [BitVec.add_zero] using read_of_grant (off := 0) c.scratchAligned (by omega : 0 + 8 ≤ b.scratch.bytes)
      (by decide) ((prior.permissions _ _).2 c.scratchRead)
  have outputWrite (off : Nat) (fit : off + 8 ≤ b.output.bytes) (aligned : off % 8 = 0) :
      (Access.write (ready.reg 20#5 + BitVec.ofNat 64 off) .double).permitted ready.mem = true := by
    rw [state.output]
    exact write_of_grant c.outputAligned fit aligned (((prior.permissions _ _).1).trans c.outputWrite)
  have scratchWrite : (Access.write (ready.reg 19#5 + 8#64) .double).permitted ready.mem = true := by
    rw [state.scratch]
    exact write_of_grant c.scratchAligned (by omega : 8 + 8 ≤ b.scratch.bytes) (by decide)
      (((prior.permissions _ _).1).trans c.scratchWrite)
  have front := seed_header_fetched base ready state.pc (c.code.preserved prior) scratchRead
    (outputWrite 8 (by omega) (by decide)) (outputWrite 16 (by omega) (by decide)) scratchWrite
  have atRegs : header.pc = routineAddress base expand + 0xb0#64 := by
    change ready.pc + 20#64 = _
    rw [state.pc, BitVec.add_assoc]
    rfl
  have back := seed_registers_fetched base header atRegs (c.code.preserved (prior.append front))
  have headPC : out.pc = routineAddress base expand + 0xd2#64 := by
    change header.pc + 34#64 = _
    rw [atRegs, BitVec.add_assoc]
    rfl
  have memory : out.mem = seedHeaderMemory b length ready.mem := by
    change header.mem = _
    simp only [header, seedHeaderState, seedOutput, setPC_mem, memory_write, state.scratch, state.output,
      state.lengthValue, capacity, seedHeaderMemory]
  have keep (r : Reg) (ne : r ≠ 5) : header.reg r = ready.reg r := by
    by_cases zero : r = 0
    · subst r
      rw [reg_zero, reg_zero]
    · simp only [header, seedHeaderState, setPC_reg, reg_write, reg_put, if_neg ne, if_neg zero]
  refine ⟨out, _, front.append back, rfl, ⟨headPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · have eq := keep 2#5 (by decide)
    simpa (config := {decide := true}) only [out, seedRegisterState, reg_advance, reg_put, if_false, eq]
      using state.sp
  · have eq := keep 19#5 (by decide)
    simpa (config := {decide := true}) only [out, seedRegisterState, reg_advance, reg_put, if_false, eq]
      using state.scratch
  · have eq := keep 20#5 (by decide)
    simpa (config := {decide := true}) only [out, seedRegisterState, reg_advance, reg_put, if_false, eq]
      using state.output
  · have eq := keep 21#5 (by decide)
    simpa (config := {decide := true}) only [out, seedRegisterState, reg_advance, reg_put, if_false, eq]
      using state.lengthValue
  · simp (config := {decide := true}) only [out, seedRegisterState, reg_advance, reg_put, if_false, if_true]
  · have eq := keep 23#5 (by decide)
    simpa (config := {decide := true}) only [out, seedRegisterState, reg_advance, reg_put, if_false, eq]
      using state.count
  · simp (config := {decide := true}) only [out, seedRegisterState, reg_advance, reg_put, if_false, if_true]
  · have eq := keep 20#5 (by decide)
    simp (config := {decide := true}) only [out, seedRegisterState, reg_advance, reg_put, if_false, if_true, eq, state.output]
  · simp (config := {decide := true}) only [out, seedRegisterState, reg_advance, reg_put, if_true]
  · intro i
    rw [memory]
    exact (seeded.infoStable i).trans (state.infoAt i)
  · intro i
    rw [memory]
    have off := c.local_contains i.val (by have := i.isLt; omega)
    have eq := seeded.stackStable _ off
    unfold Arm64.Memory.read8
    rw [eq]
    exact state.keyAt i
  · intro i
    exact Fin.elim0 i
  · intro prev impossible
    omega
  · rw [memory]
    exact seeded.scratchSize
  · rw [memory]
    exact seeded.outputSize
  · rw [memory]
    exact seeded.outputOffset
  · rw [memory]
    exact seeded.outputCount
  · intro i
    have hi := i.isLt
    simp only [hkdfPrefix_size, Nat.mul_zero, Nat.min_zero] at hi
    omega
  · intro p on
    rw [memory, seeded.stackStable p (c.saved_inside p on)]
    exact state.spills p on
  · rw [memory]
    exact seeded.frame

  · apply state.platform.trans
    intro r hr
    rcases hr with rfl | rfl <;>
      simpa (config := {decide := true}) only [out, seedRegisterState, reg_advance, reg_put, if_false]
        using keep _ (by decide)
  · intro _
    rw [memory]
    exact seeded.exactFrame

theorem LoopInvariant.finished_output {base b s head prk info length iteration}
    (inv : LoopInvariant base b s head prk info length iteration) (complete : iteration = hkdfBlockCount length) :
    EncodedByteList head.mem b.output.base ⟨b.output.bytes, 24, hkdfExpandBytes prk.bytes info.bytes length⟩ := by
  apply encoded_hkdf_output _ _ _ _ _ _ inv.outputSize inv.outputOffset inv.outputCount
  intro i
  have prefixEq := (congrArg (hkdfPrefix prk.bytes info.bytes length) complete).trans
    (hkdfPrefix_complete prk.bytes info.bytes length)
  have index : i.val < (hkdfPrefix prk.bytes info.bytes length iteration).size := by
    rw [prefixEq, hkdfExpandBytes_size]
    exact i.isLt
  exact (inv.outputAt ⟨i.val, index⟩).trans (congrArg (fun a : ByteArray => a[i.val]!.toBitVec) prefixEq)

end Crypto.HKDFSHA256.RISCV64
