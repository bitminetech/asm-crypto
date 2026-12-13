import Proofs.X86_64.SHAOutputBytes

namespace Crypto.X86_64.SHA

open X86 EthLib.Cryptography.Hash.Sha256
open Crypto.Reference.ByteLayout (implPaddedBytes)
open Crypto.ARM64.Imported (paddingBlockCount)

def preparedCallCode (data : ByteArray) : List Instr :=
  preparedLoopsCode (data.size / 64) (paddingBlockCount data) ++ digestInterleave ++ digestReturn

structure PreparedResult (s out : Cpu) (data : ByteArray) : Prop where
  live : out.stopped = false
  pc : out.rip = s.mem.readSize .q (s.regs.get .rsp + 0x88)
  stack : out.regs.get .rsp = s.regs.get .rsp + 0x90
  status : out.regs.get .rax = 0
  regs : ∀ r, r ≠ .rsp → r ≠ .rax → r ≠ .r8 → r ≠ .r11 → r ≠ .rdx → out.regs.get r = s.regs.get r
  frame : ∀ p, (∀ j, j < 32 → p ≠ s.regs.get .rsi + BitVec.ofNat 64 j) → out.mem.read p = s.mem.read p
  digest : outputBytes out.mem (s.regs.get .rsi) = EthLib.Base.packBytes (hash32 data)

/-- From the real post-preparation state, the recorded SHA-NI code runs both
block phases, writes the pinned EthLib digest, and restores the return stack. -/
theorem prepared_call (base : Val) (s : Cpu) (data : ByteArray)
    (bound : data.size < 2 ^ 61)
    (input : ∀ i : Fin data.size,
      s.mem.read (s.regs.get .rdx + BitVec.ofNat 64 i.val) = (data.get! i.val).toBitVec)
    (pad : ∀ i : Fin (64 * paddingBlockCount data),
      s.mem.read (s.regs.get .rsp + BitVec.ofNat 64 i.val) =
        ((implPaddedBytes data).get! (64 * (data.size / 64) + i.val)).toBitVec)
    (loaded : ImageLoaded base s) (running : s.stopped = false) (rip : s.rip = base + 0xd1)
    (branchExit : canonical (base + 0x37c) = true) (branchLoop : canonical (base + 0xd1) = true)
    (branchDigest : canonical (base + 0x38f) = true) (aligned : base.toNat % 16 = 0)
    (count : s.regs.get .r8 = BitVec.ofNat 64 (data.size / 64))
    (phase : s.regs.get .r11 = BitVec.ofNat 64 (paddingBlockCount data))
    (pool : s.regs.get .rax = base + BitVec.ofNat 64 (constantsOffset + 128))
    (mask : s.getXmm .x8 = shuffleMask)
    (first : s.getXmm .x1 = abef Spec.initial) (second : s.getXmm .x2 = cdgh Spec.initial)
    (codeOutside : ∀ k, k < image.size → ∀ j, j < 32 →
      base + BitVec.ofNat 64 k ≠ s.regs.get .rsi + BitVec.ofNat 64 j)
    (returnOutside : ∀ k, k < 8 → ∀ j, j < 32 →
      s.regs.get .rsp + (0x88 : Val) + BitVec.ofNat 64 k ≠ s.regs.get .rsi + BitVec.ofNat 64 j)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 0x88)) = true) :
    ∃ out, LoadedSteps base (preparedCallCode data) s out ∧ PreparedResult s out data := by
  obtain ⟨middle, ran, pc, live, mem, keep, sameMask, hash1, hash2⟩ :=
    prepared_loops_reference base s data bound input pad loaded running rip branchExit branchLoop branchDigest aligned
      count phase pool mask first second
  have middleLoaded : ImageLoaded base middle := by
    intro off inside
    rw [mem]
    exact loaded off inside
  have poolAligned : (middle.regs.get .rax).toNat % 16 = 0 := by
    rw [keep .rax (by decide) (by decide) (by decide), pool, BitVec.toNat_add, BitVec.toNat_ofNat]
    simp only [constantsOffset, Nat.reduceAdd, Nat.reducePow, Nat.reduceMod]
    omega
  let h := Spec.blocks (Spec.padded data) Spec.initial ((Spec.padded data).size / 64)
  obtain ⟨store, repacked, storePC, storeLive, storeMem, storeRegs, got1, got2⟩ :=
    digest_interleave_loaded base middle h middleLoaded live pc poolAligned sameMask hash1 hash2
  have sameMem : store.mem = s.mem := storeMem.trans mem
  have rsp : store.regs.get .rsp = s.regs.get .rsp := by
    rw [storeRegs, keep .rsp (by decide) (by decide) (by decide)]
  have rsi : store.regs.get .rsi = s.regs.get .rsi := by
    rw [storeRegs, keep .rsi (by decide) (by decide) (by decide)]
  have storeLoaded : ImageLoaded base store := by
    intro off inside
    rw [sameMem]
    exact loaded off inside
  obtain ⟨out, returned, ready, retPC, outputRegs, outputMem⟩ :=
    digest_return base store storeLoaded storeLive storePC
      (by rw [rsi]; exact codeOutside) (by rw [rsp, rsi]; exact returnOutside)
      (by rw [sameMem, rsp]; exact target)
  refine ⟨out, (ran.append repacked).append returned, ⟨ready, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [retPC, sameMem, rsp]
  · rw [outputRegs, Regs.get_set_same, rsp]
  · rw [outputRegs, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rax), Regs.get_set_same]
  · intro r nrsp nrax n8 n11 nd
    rw [outputRegs, Regs.get_set_ne _ _ _ _ nrsp.symm, Regs.get_set_ne _ _ _ _ nrax.symm,
      storeRegs, keep r n8 n11 nd]
  · intro p outside
    rw [outputMem, sameMem, rsi]
    exact writeDigest_frame _ _ _ _ _ outside
  · rw [outputMem, sameMem, rsi, got1, got2, writeDigest_spec, hash32_eq_spec data bound]
    rfl

end Crypto.X86_64.SHA
