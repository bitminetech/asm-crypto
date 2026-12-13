import Proofs.ARM64.SHAInitialize

namespace Crypto.ARM64.SHA

open EthLib.Cryptography.Hash.Sha256
open Crypto.Reference.ByteLayout (implPaddedBytes)
open Crypto.ARM64.Imported (memoryBytes32 nonvolatile paddingBlockCount)

structure PreparedResult (s out : Arm64.State) (data : ByteArray) : Prop where
  pc : out.pc = s.readReg64 .x30
  live : out.status = .Running
  stack : out.sp = s.sp + 128
  status : out.readReg64 .x0 = 0
  digest : memoryBytes32 out.mem (s.readReg64 .x1) = (hash32 data).map UInt8.toBitVec
  frame : ∀ p, 32 ≤ (p - s.readReg64 .x1).toNat → out.mem.cells p = s.mem.cells p
  fpStatus : out.fpsr = s.fpsr
  vectors : PreservedVectors s out
  threadPointer : out.tpidrEl0 = s.tpidrEl0
  saved : nonvolatile out = nonvolatile s

set_option maxRecDepth 8192 in
theorem prepared_call (base : BitVec 64) (s : Arm64.State) (data : ByteArray)
    (bound : data.size < 2 ^ 61) (code : (program base).CodeLoaded s.mem)
    (pc : s.pc = base + 0x84) (live : s.status = .Running)
    (count : s.readReg64 .x3 = BitVec.ofNat 64 (data.size / 64))
    (phase : s.readReg64 .x6 = BitVec.ofNat 64 (paddingBlockCount data))
    (reads : ∀ j, j < data.size / 64 → s.mem.canRead (s.readReg64 .x2 + BitVec.ofNat 64 (64 * j)) 64 = true)
    (stackReads : ∀ j, j < paddingBlockCount data → s.mem.canRead (s.sp + BitVec.ofNat 64 (64 * j)) 64 = true)
    (input : ∀ i : Fin data.size,
      s.mem.read8 (s.readReg64 .x2 + BitVec.ofNat 64 i.val) = (data.get! i.val).toBitVec)
    (pad : ∀ i : Fin (64 * paddingBlockCount data),
      s.mem.read8 (s.sp + BitVec.ofNat 64 i.val) =
        ((implPaddedBytes data).get! (64 * (data.size / 64) + i.val)).toBitVec)
    (output : s.mem.canWrite (s.readReg64 .x1) 32 = true) (aligned : s.sp.toNat % 16 = 0)
    (outside : ∀ j, j < (program base).code.length →
      32 ≤ (base + BitVec.ofNat 64 j - s.readReg64 .x1).toNat) :
    ∃ out, ObservedExecution base s out true ∧ PreparedResult s out data := by
  obtain ⟨a, initRun, init⟩ := init_loaded base s code live pc
  have aCode : (program base).CodeLoaded a.mem := by rw [init.mem]; exact code
  have aCount := (init.gpr .x3 (by decide) (by decide)).trans count
  have aPhase := (init.gpr .x6 (by decide) (by decide)).trans phase
  have aInput := init.gpr .x2 (by decide) (by decide)
  obtain ⟨b, loopsRun, loops⟩ := prepared_loops base a data bound aCode init.pc (init.live.trans live)
    aCount aPhase init.key init.initial (by simpa only [init.mem, aInput])
    (by simpa only [init.mem, init.stack]) (by simpa only [init.mem, aInput])
    (by simpa only [init.mem, init.stack])
  have bCode : (program base).CodeLoaded b.mem := by rw [loops.mem]; exact aCode
  have bOutput : b.readReg64 .x1 = s.readReg64 .x1 :=
    (loops.stableGpr .x1 (by decide) (by decide) (by decide) (by decide)).trans (init.gpr .x1 (by decide) (by decide))
  have blr : b.readReg64 .x30 = s.readReg64 .x30 :=
    (loops.stableGpr .x30 (by decide) (by decide) (by decide) (by decide)).trans (init.gpr .x30 (by decide) (by decide))
  obtain ⟨out, tailRun, done_⟩ := return_loaded base b bCode loops.live loops.pc
    (by simpa only [loops.mem, init.mem, bOutput]) (by simpa only [loops.stack, init.stack])
    (by simpa only [bOutput])
  refine ⟨out, chain initRun (chain loopsRun tailRun), ⟨done_.pc.trans blr, done_.live, ?_, done_.status,
    ?_, ?_, done_.fpStatus.trans (loops.fpStatus.trans init.fpStatus),
    done_.vectors.trans (loops.vectors.trans init.vectors),
    done_.threadPointer.trans (loops.threadPointer.trans init.threadPointer), ?_⟩⟩
  · rw [done_.stack, loops.stack, init.stack]
  · rw [done_.mem, ← bOutput]
    exact output_bytes b data bound loops.digest
  · intro p sep
    rw [done_.mem, digest_memory_frame b p (by rw [bOutput]; exact sep), loops.mem, init.mem]
  · rw [done_.nonvolatile]
    funext i
    have bi := i.isLt
    let r := Arm64.Reg.gpr (BitVec.ofNat 5 (18 + i.val))
    have rn (k : BitVec 5) (hk : k.toNat < 18) : r ≠ Arm64.Reg.gpr k := by
      intro failure
      have eq := congrArg BitVec.toNat (Arm64.Reg.gpr.inj failure)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at eq
      omega
    change b.readReg64 r = s.readReg64 r
    exact (loops.stableGpr r (rn 2 (by decide)) (rn 3 (by decide)) (rn 6 (by decide))
      (rn 10 (by decide))).trans (init.gpr r (rn 4 (by decide)) (rn 9 (by decide)))

end Crypto.ARM64.SHA
