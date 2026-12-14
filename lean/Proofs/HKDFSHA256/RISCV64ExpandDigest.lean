import Proofs.HKDFSHA256.RISCV64ExpandFinishResources
import Proofs.HKDFSHA256.RISCV64ExpandMessage
import Proofs.HKDFSHA256.BlockDigest

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64 Crypto.Baseline Crypto.Reference EthLib.Cryptography.Hash
open Crypto.ARM64.Imported (caller_region_read caller_region_contains_offset)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_slice)
open Crypto.HMACSHA256.RISCV64 (routineAddress finish shaAddress ProgramExecution runOpsEvents enteredFrame
  frameSlot finish_execution_from_caller_status FinishTrace setPC_reg)

set_option maxRecDepth 8192
set_option maxHeartbeats 5400000

open Crypto.HMACSHA256.RISCV64 (PreservesPointers)

structure DigestReady (base : Addr) (b : ExpandBuffers) (s head out : CPU) (prk info : ByteList)
    (length iteration : Nat) : Prop where
  pc : out.pc = routineAddress base expand + 0x182#64
  sp : out.reg 2#5 = localStack s
  kept : ∀ i : Fin 8, out.reg (BitVec.ofNat 5 (19 + i.val)) = head.reg (BitVec.ofNat 5 (19 + i.val))
  keyAt : ∀ i : Fin 64, out.mem.read8 (localStack s + BitVec.ofNat 64 i.val) = (hmacKey prk)[i.val].toBitVec
  infoAt : ∀ i : Fin info.bytes.size, out.mem.read8 (b.scratch.base + 128#64 + BitVec.ofNat 64 i.val) =
    info.bytes[i.val]!.toBitVec
  digest : ∀ i : Fin (Hkdf.block prk.bytes info.bytes (iteration + 1)).size,
    out.mem.read8 (localStack s + 64#64 + BitVec.ofNat 64 i.val) =
      (Hkdf.block prk.bytes info.bytes (iteration + 1))[i.val]!.toBitVec
  scratchInner : EncodedByteList out.mem (b.scratch.base + 8#64)
    (hkdfBlockInner prk info iteration b.scratch.bytes)
  innerSize : out.mem.read64 (b.scratch.base + 8#64) = BitVec.ofNat 64 (b.scratch.bytes - 8)
  outputStable : ∀ p, b.output.Contains p → out.mem.cells p = head.mem.cells p
  spills : ∀ p, (savedFrame s).Contains p → out.mem.cells p = (enteredFrame .hkdfExpand s).mem.cells p
  frame : ∀ p, ¬ b.stack.Contains p → ¬ (expandScratchWritten b info).Contains p →
    ¬ (expandOutputWritten b length).Contains p → out.mem.cells p = s.mem.cells p
  platform : PreservesPointers s out

theorem ExpandCall.finish_block {base s b prk info length iteration head ready events}
    (c : ExpandCall base s b prk info length) (room : ExpandRoom b info length)
    (prior : ProgramExecution base s events ready) (inv : LoopInvariant base b s head prk info length iteration)
    (body : MessageReady base b s head ready prk info iteration) :
    ∃ out obs traced, ProgramExecution base ready obs out ∧
      obs.length ≤ 79 + callSteps (hkdfBlockInner prk info iteration b.scratch.bytes).bytes.size + callSteps 96 ∧
      DigestReady base b s head out prk info length iteration ∧
      obs = runOpsEvents finishCallCode ready ++ traced ∧
      FinishTrace base (finishCallState base ready) (hkdfBlockInner prk info iteration b.scratch.bytes) (hmacKey prk) traced := by
  let called := finishCallState base ready
  let inner := hkdfBlockInner prk info iteration b.scratch.bytes
  have scratch : ready.reg 19#5 = b.scratch.base :=
    (body.kept _ (by decide) (by decide) (by decide) (by decide)).trans inv.scratch
  have args := make_finish_arguments body.pc body.sp scratch
  have stage := finish_call_fetched base ready body.pc (c.code.preserved prior)
  have through := prior.append stage
  have cap : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  have stackSize : b.stack.bytes = 928 := congrArg Region.bytes c.stack_eq
  have writtenInside (p : Addr) (on : InnerWrites b info iteration p) : b.scratch.Contains p :=
    regionSlice_inside _ _ _ c.valid.scratch (by omega) p (inner_writes_subset c.valid room iteration p on)
  have stackStable (p : Addr) (on : b.stack.Contains p) : ¬ InnerWrites b info iteration p :=
    fun hit => c.valid.stackScratch p ⟨on, writtenInside p hit⟩
  have keyBefore (i : Fin 64) :
      ready.mem.read8 (localStack s + BitVec.ofNat 64 i.val) = (hmacKey prk)[i.val].toBitVec :=
    (body.frame.read8 (stackStable _ (c.local_contains i.val (by have := i.isLt; omega)))).trans (inv.keyAt i)
  have linkAligned : (called.reg 1#5).toNat % 2 = 0 := by
    rw [args.link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, c.code.aligned]
    decide
  have reserve := caller_region_read s.mem b.stack c.valid.stack c.stackRead 480 240 (by omega)
  have reserveW := Crypto.ARM64.Imported.caller_region_write s.mem b.stack c.valid.stack c.stackWrite 480 240 (by omega)
  have reserveBase : b.stack.base + 480#64 = localStack s - 240#64 := by
    have h := c.local_region 0 1
    have localAddr : b.stack.base + 720#64 = localStack s := by
      simpa only [regionSlice, BitVec.add_zero] using congrArg Region.base h
    rw [← localAddr, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have keyRead := (c.local_grants 0 64 (by decide)).1
  have code := c.finishCode.preserved through
  obtain ⟨out, obs, ran, bound, sp, pc, regs, digest, outside, trace, _, pointers⟩ :=
    finish_execution_from_caller_status base called inner (hmacKey prk) (b.scratch.bytes - 8) rfl
      (hkdfBlockInner_layout _ _ _ _ room.scratch) (le_refl _)
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.data.scratchSize)
      (hkdfBlockInner_hash_length _ _ _ _ c.data.infoLength)
      (by rw [args.source, args.memory]; exact body.encoded)
      (by rw [args.keyPtr, args.memory]; exact keyBefore)
      (c.finish_grants through args) (c.shaCode.preserved_by_execution through) code.loaded
      code.aligned code.executable (by rw [args.sp]; exact c.local_below)
      (by rw [args.sp]; rw [← reserveBase]; exact (through.permissions _ _).2 reserve)
      (by rw [args.sp]; rw [← reserveBase]; exact ((through.permissions _ _).1).trans reserveW)
      (args.keyPtr.symm ▸ c.local_alignment)
      (by rw [args.keyPtr]; exact (through.permissions _ _).2 (by simpa only [BitVec.add_zero] using keyRead))
      linkAligned
  have workEq : (⟨called.reg 2#5 - 720#64, 720⟩ : Region) = regionSlice b.stack 0 720 := by
    rw [args.sp, c.stack_eq, stackRegion_slice _ _ _ _ (by decide), localStack, BitVec.sub_sub]
    rfl
  have digestEq : (⟨called.reg 12#5, 32⟩ : Region) = regionSlice b.stack 784 32 := by
    rw [args.digest]
    exact (c.local_region 64 32).symm
  let modified := fun p => (regionSlice b.stack 0 720).Contains p ∨ (regionSlice b.stack 784 32).Contains p
  have finished : MemoryFrame modified ready.mem out.mem := by
    intro p off
    rw [← args.memory]
    apply outside p
    · rw [workEq]
      exact fun hit => off (.inl hit)
    · rw [digestEq]
      exact fun hit => off (.inr hit)
  have modifiedInside (p : Addr) (on : modified p) : b.stack.Contains p :=
    on.elim (c.stack_slice_inside 0 720 (by decide) p) (c.stack_slice_inside 784 32 (by decide) p)
  have keep (i : Fin 8) :
      out.reg (BitVec.ofNat 5 (19 + i.val)) = head.reg (BitVec.ofNat 5 (19 + i.val)) := by
    have idx : ∀ j : Fin 8, (frameSlot (4 + j.val)).register = BitVec.ofNat 5 (19 + j.val) := by decide +kernel
    have preserved := regs ⟨4 + i.val, by have := i.isLt; omega⟩
    change out.reg (frameSlot (4 + i.val)).register = called.reg (frameSlot (4 + i.val)).register at preserved
    rw [idx i] at preserved
    have no (r : Nat) (lo : r < 19 ∨ 26 < r) (limit : r < 32) :
        BitVec.ofNat 5 (19 + i.val) ≠ BitVec.ofNat 5 r := by
      intro eq
      have n := congrArg BitVec.toNat eq
      have hi := i.isLt
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt limit] at n
      rcases lo with h | h <;> omega
    have regsEq : called.reg (BitVec.ofNat 5 (19 + i.val)) = ready.reg (BitVec.ofNat 5 (19 + i.val)) := by
      have z : BitVec.ofNat 5 (19 + i.val) ≠ (0 : Reg) := no 0 (.inl (by decide)) (by decide)
      have a : BitVec.ofNat 5 (19 + i.val) ≠ (1 : Reg) := no 1 (.inl (by decide)) (by decide)
      have b : BitVec.ofNat 5 (19 + i.val) ≠ (10 : Reg) := no 10 (.inl (by decide)) (by decide)
      have c : BitVec.ofNat 5 (19 + i.val) ≠ (11 : Reg) := no 11 (.inl (by decide)) (by decide)
      have d : BitVec.ofNat 5 (19 + i.val) ≠ (12 : Reg) := no 12 (.inl (by decide)) (by decide)
      simp only [called, finishCallState, setPC_reg, reg_put, if_neg z, if_neg a, if_neg b, if_neg c, if_neg d]
    exact preserved.trans (regsEq.trans (body.kept _ (no 5 (.inl (by decide)) (by decide))
      (no 6 (.inl (by decide)) (by decide)) (no 29 (.inr (by decide)) (by decide)) (no 31 (.inr (by decide)) (by decide))))
  have scratchStable (p : Addr) (on : b.scratch.Contains p) : ¬ modified p :=
    fun hit => c.valid.stackScratch p ⟨modifiedInside p hit, on⟩
  have keySlice : (regionSlice b.stack 720 64).base = localStack s := by
    simpa only [BitVec.add_zero] using congrArg Region.base (c.local_region 0 64)
  refine ⟨out, _, obs, stage.append ran, ?_, ⟨pc.trans args.link, sp.trans args.sp, keep, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, trace⟩
  · have count : (runOpsEvents finishCallCode ready).length = 4 := rfl
    rw [List.length_append, count]
    dsimp only [inner] at bound
    omega
  · intro i
    have on : (regionSlice b.stack 720 64).Contains (localStack s + BitVec.ofNat 64 i.val) := by
      rw [← keySlice]
      exact caller_region_contains_offset _ (regionSlice_valid _ _ _ c.valid.stack (by omega)) _ i.isLt
    apply Eq.trans (finished.read8 _) (keyBefore i)
    rintro (work | output)
    · exact regionSlices_disjoint _ 0 720 720 64 c.valid.stack (by decide) (by omega) _ ⟨work, on⟩
    · exact regionSlices_disjoint _ 720 64 784 32 c.valid.stack (by decide) (by omega) _ ⟨on, output⟩
  · intro i
    have on : b.scratch.Contains (b.scratch.base + 128#64 + BitVec.ofNat 64 i.val) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.valid.scratch _ (by have := i.isLt; omega)
    exact (finished.read8 (scratchStable _ on)).trans
      ((body.frame.read8 (inner_writes_disjoint_info c.valid room iteration i)).trans (inv.infoAt i))
  · intro i
    rw [args.digest] at digest
    exact hkdf_digest_byte prk info iteration b.scratch.bytes _ _ digest i
  · let source := regionSlice b.scratch 8 (b.scratch.bytes - 8)
    have valid : source.Valid := regionSlice_valid _ _ _ c.valid.scratch (by omega)
    have fit : 8 + (b.scratch.bytes - 8) ≤ b.scratch.bytes := by omega
    exact body.encoded.preserved (hkdfBlockInner_layout _ _ _ _ room.scratch) (Nat.le_refl _) valid
      (fun p on => finished p (scratchStable p (regionSlice_inside _ _ _ c.valid.scratch fit p on)))
  · have n := body.frame.read_word (regionSlice b.scratch 8 8)
      (regionSlice_valid _ _ _ c.valid.scratch (by omega)) (inner_writes_disjoint_size c.valid room iteration) 0
      (by change 8 ≤ 8; decide)
    simp only [regionSlice, BitVec.add_zero] at n
    exact (finished.read_word b.scratch c.valid.scratch scratchStable 8 (by omega)).trans (n.trans inv.innerSize)
  · intro p on
    exact (finished p (fun h => c.valid.stackOutput p ⟨modifiedInside p h, on⟩)).trans
      (body.frame p (fun h => c.valid.scratchOutput p ⟨writtenInside p h, on⟩))
  · intro p on
    have eq : savedFrame s = regionSlice b.stack 816 104 := (c.local_region 96 104).symm
    have stable : ¬ modified p := by
      rintro (work | output)
      · exact regionSlices_disjoint _ 0 720 816 104 c.valid.stack (by decide) (by omega) p ⟨work, eq ▸ on⟩
      · exact regionSlices_disjoint _ 784 32 816 104 c.valid.stack (by decide) (by omega) p ⟨output, eq ▸ on⟩
    exact (finished p stable).trans ((body.frame p (stackStable p (c.saved_inside p on))).trans (inv.spills p on))
  · intro p stack scratchOff output
    exact (finished p (fun h => stack (modifiedInside p h))).trans
      ((body.frame p (fun h => scratchOff (inner_writes_subset c.valid room iteration p h))).trans
        (inv.frame p stack scratchOff output))

  · refine (inv.platform.trans ?_).trans pointers
    intro r hr
    rcases hr with rfl | rfl <;>
      simpa (config := {decide := true}) only [called, finishCallState, setPC_reg, reg_put, if_false]
        using body.kept _ (by decide) (by decide) (by decide) (by decide)

end Crypto.HKDFSHA256.RISCV64
