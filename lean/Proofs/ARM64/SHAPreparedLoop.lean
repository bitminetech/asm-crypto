import Proofs.ARM64.SHABlockLoop
import Proofs.ARM64.ImportedReferenceLayout

namespace Crypto.ARM64.SHA

open EthLib.Cryptography.Hash.Sha256
open Crypto.Reference.ByteLayout (implPaddedBytes paddedBlock)
open Crypto.Reference.WordModel (paddedSpecBlock paddedSpecFold toState compress H0_256 fin_foldl_ext)
open Crypto.ARM64.Imported (memoryBlock memoryBytes64 memoryBlock_reference memoryBlock_complete_reference
  paddingBlockCount paddingBlockCount_bounds padded_block_count)

private theorem compressBlocks_fold (m : Arm64.Memory) (ptr : BitVec 64) (h : Spec.State) (n : Nat) :
    compressBlocks m ptr h n = Fin.foldl n (fun h i =>
      Spec.compression (memoryBlock m (ptr + BitVec.ofNat 64 (64 * i.val))) h) h := by
  induction n generalizing ptr h with
  | zero => simp [compressBlocks]
  | succ n ih =>
    rw [compressBlocks, ih, Fin.foldl_succ]
    have step : (fun (h : Spec.State) (i : Fin n) =>
        Spec.compression (memoryBlock m (ptr + 64 + BitVec.ofNat 64 (64 * i.val))) h) =
        (fun h i => Spec.compression (memoryBlock m (ptr + BitVec.ofNat 64 (64 * i.succ.val))) h) := by
      funext h i
      have addr : ptr + 64 + BitVec.ofNat 64 (64 * i.val) =
          ptr + BitVec.ofNat 64 (64 * i.succ.val) := by
        change ptr + 64#64 + _ = _
        simp only [Fin.val_succ, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
        rw [BitVec.add_comm (64#64)]
      rw [addr]
    rw [step]
    simp

private theorem padding_block (s : Arm64.State) (data : ByteArray)
    (padding : ∀ i : Fin (64 * paddingBlockCount data),
      s.mem.read8 (s.sp + BitVec.ofNat 64 i.val) =
        ((implPaddedBytes data).get! (64 * (data.size / 64) + i.val)).toBitVec)
    (i : Fin (paddingBlockCount data)) :
    memoryBlock s.mem (s.sp + BitVec.ofNat 64 (64 * i.val)) =
      paddedSpecBlock data (data.size / 64 + i.val) := by
  have bytes : memoryBytes64 s.mem (s.sp + BitVec.ofNat 64 (64 * i.val)) =
      paddedBlock data (data.size / 64 + i.val) := by
    apply Vector.ext
    intro j hj
    simp only [memoryBytes64, paddedBlock, Vector.getElem_ofFn]
    apply UInt8.eq_of_toBitVec_eq
    have ih := i.isLt
    simpa only [BitVec.ofNat_add, BitVec.add_assoc, Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.add_assoc]
      using padding ⟨64 * i.val + j, by omega⟩
  exact (memoryBlock_reference _ _).trans (congrArg Crypto.Reference.WordModel.blockWords bytes)

theorem prepared_digest_reference (s : Arm64.State) (data : ByteArray)
    (input : ∀ i : Fin data.size,
      s.mem.read8 (s.readReg64 .x2 + BitVec.ofNat 64 i.val) = (data.get! i.val).toBitVec)
    (pad : ∀ i : Fin (64 * paddingBlockCount data),
      s.mem.read8 (s.sp + BitVec.ofNat 64 i.val) =
        ((implPaddedBytes data).get! (64 * (data.size / 64) + i.val)).toBitVec) :
    compressBlocks s.mem s.sp
      (compressBlocks s.mem (s.readReg64 .x2) Spec.initial (data.size / 64))
      (paddingBlockCount data) = toState (paddedSpecFold data ((implPaddedBytes data).size / 64)) := by
  rw [compressBlocks_fold, compressBlocks_fold, padded_block_count, paddedSpecFold, Fin.foldl_add]
  have full := fin_foldl_ext (data.size / 64)
    (fun h i => Spec.compression (memoryBlock s.mem (s.readReg64 .x2 + BitVec.ofNat 64 (64 * i.val))) h)
    (fun h i => Spec.compression (paddedSpecBlock data i.val) h) Spec.initial
    (fun h i => congrArg (fun block => Spec.compression block h) (memoryBlock_complete_reference s data input i))
  rw [full]
  have pads := fin_foldl_ext (paddingBlockCount data)
    (fun h i => Spec.compression (memoryBlock s.mem (s.sp + BitVec.ofNat 64 (64 * i.val))) h)
    (fun h i => Spec.compression (paddedSpecBlock data (data.size / 64 + i.val)) h)
    (Fin.foldl (data.size / 64) (fun h i => Spec.compression (paddedSpecBlock data i.val) h) Spec.initial)
    (fun h i => congrArg (fun block => Spec.compression block h) (padding_block s data pad i))
  rw [pads]
  have liftFold (n : Nat) (g : Fin n → Crypto.Reference.WordModel.Block)
      (init : Crypto.Reference.WordModel.Hash) :
      toState (Fin.foldl n (fun h i => compress h (g i)) init) =
        Fin.foldl n (fun h i => Spec.compression (g i) h) (toState init) := by
    induction n generalizing init with
    | zero => simp
    | succ n ih =>
      rw [Fin.foldl_succ, Fin.foldl_succ, ih]
      rfl
  rw [liftFold, liftFold]
  rfl

structure PhasesDone (base : BitVec 64) (s out : Arm64.State) (data : ByteArray) : Prop where
  pc : out.pc = base + 0x27c
  live : out.status = .Running
  mem : out.mem = s.mem
  stack : out.sp = s.sp
  stableGpr : ∀ r, r ≠ .x2 → r ≠ .x3 → r ≠ .x6 → r ≠ .x10 → out.readReg64 r = s.readReg64 r
  fpStatus : out.fpsr = s.fpsr
  vectors : PreservedVectors s out
  threadPointer : out.tpidrEl0 = s.tpidrEl0
  digest : (out.readVReg128 0, out.readVReg128 1) =
      pack (paddedSpecFold data ((implPaddedBytes data).size / 64))

set_option maxRecDepth 8192 in
theorem prepared_loops (base : BitVec 64) (s : Arm64.State) (data : ByteArray)
    (bound : data.size < 2 ^ 61)
    (code : (program base).CodeLoaded s.mem) (pc : s.pc = base + 0x90)
    (live : s.status = .Running) (count : s.readReg64 .x3 = BitVec.ofNat 64 (data.size / 64))
    (phase : s.readReg64 .x6 = BitVec.ofNat 64 (paddingBlockCount data))
    (key : s.readReg64 .x4 = base + 0x2a0)
    (initial : (s.readVReg128 0, s.readVReg128 1) = pack Spec.initial.words)
    (reads : ∀ j, j < data.size / 64 → s.mem.canRead (s.readReg64 .x2 + BitVec.ofNat 64 (64 * j)) 64 = true)
    (stackReads : ∀ j, j < paddingBlockCount data → s.mem.canRead (s.sp + BitVec.ofNat 64 (64 * j)) 64 = true)
    (input : ∀ i : Fin data.size,
      s.mem.read8 (s.readReg64 .x2 + BitVec.ofNat 64 i.val) = (data.get! i.val).toBitVec)
    (pad : ∀ i : Fin (64 * paddingBlockCount data),
      s.mem.read8 (s.sp + BitVec.ofNat 64 i.val) =
        ((implPaddedBytes data).get! (64 * (data.size / 64) + i.val)).toBitVec) :
    ∃ out, ObservedExecution base s out ∧ PhasesDone base s out data := by
  obtain ⟨a, first, full⟩ :=
    compression_loop base s (data.size / 64) Spec.initial (by omega) code pc live count key reads initial
  have codeA : (program base).CodeLoaded a.mem := by rw [full.mem]; exact code
  have nonzero : a.readReg64 .x6 ≠ 0#64 := by
    rw [full.phase, phase]
    unfold paddingBlockCount
    split <;> decide
  let b := paddingState base a
  have switch := padding_phase_loaded base a codeA full.live full.pc nonzero
  have bCount : b.readReg64 .x3 = BitVec.ofNat 64 (paddingBlockCount data) := by
    simp [b, paddingState, full.phase, phase]
  have bKey : b.readReg64 .x4 = base + 0x2a0 := by simp [b, paddingState, full.pool, key]
  have bSrc : b.readReg64 .x2 = s.sp := by simp [b, paddingState, full.stack]
  have bReads (j : Nat) (hj : j < paddingBlockCount data) :
      b.mem.canRead (b.readReg64 .x2 + BitVec.ofNat 64 (64 * j)) 64 = true := by
    rw [bSrc, show b.mem = a.mem from rfl, full.mem]
    exact stackReads j hj
  let state := compressBlocks s.mem (s.readReg64 .x2) Spec.initial (data.size / 64)
  obtain ⟨c, second, tail⟩ := compression_loop base b (paddingBlockCount data) state
    (by have := (paddingBlockCount_bounds data).2; omega) codeA rfl full.live bCount bKey bReads full.digest
  have stop : c.readReg64 .x6 = 0#64 := tail.phase.trans (by rfl)
  have codeC : (program base).CodeLoaded c.mem := by rw [tail.mem]; exact codeA
  have digest := phase_gate_loaded base c codeC tail.live tail.pc
  rw [if_pos stop] at digest
  refine ⟨c.setPC (base + 0x27c), chain first (chain switch (chain second digest)),
    ⟨rfl, tail.live, tail.mem.trans full.mem, tail.stack.trans full.stack, ?_,
      tail.fpStatus.trans full.fpStatus, tail.vectors.trans full.vectors,
      tail.threadPointer.trans full.threadPointer, ?_⟩⟩
  · intro r r2 r3 r6 r10
    refine (tail.stableGpr r r2 r3 r10).trans (?_ : b.readReg64 r = a.readReg64 r) |>.trans
      (full.stableGpr r r2 r3 r10)
    cases r with
    | sp | xzr => rfl
    | gpr i =>
      have h2 : i ≠ 2#5 := fun h => r2 (congrArg Arm64.Reg.gpr h)
      have h3 : i ≠ 3#5 := fun h => r3 (congrArg Arm64.Reg.gpr h)
      have h6 : i ≠ 6#5 := fun h => r6 (congrArg Arm64.Reg.gpr h)
      simp [b, paddingState, Arm64.State.setPC, Arm64.State.readReg64, Arm64.State.writeReg64,
        Arm64.RegFile.read, Arm64.RegFile.write, h2, h3, h6]
  · change (c.readVReg128 0, c.readVReg128 1) = _
    rw [tail.digest, bSrc, show b.mem = a.mem from rfl, full.mem,
      show state = _ from rfl, prepared_digest_reference s data input pad]
    rfl


structure PhasesEntry (base : BitVec 64) (s : Arm64.State) (n pad : Nat) (h : Spec.State) : Prop where
  loop : LoopEntry base s n h
  padCount : s.readReg64 .x6 = BitVec.ofNat 64 pad
  padRead : ∀ j, j < pad → s.mem.canRead (s.sp + BitVec.ofNat 64 (64*j)) 64 = true

private theorem padding_entry {base s a n pad h}
    (entry : PhasesEntry base s n pad h) (done_ : LoopDone base s a n h)
    (small : pad < 2^64) :
    LoopEntry base (paddingState base a) pad (compressBlocks s.mem (s.readReg64 .x2) h n) := by
  have bCount : (paddingState base a).readReg64 .x3 = BitVec.ofNat 64 pad := by
    simp [paddingState,done_.phase,entry.padCount]
  have bKey : (paddingState base a).readReg64 .x4 = base + 0x2a0 := by
    simp [paddingState,done_.pool,entry.loop.pool]
  have bSrc : (paddingState base a).readReg64 .x2 = s.sp := by simp [paddingState,done_.stack]
  have code : (program base).CodeLoaded a.mem := by rw [done_.mem]; exact entry.loop.code
  refine ⟨small,code,rfl,done_.live,bCount,bKey,?_,done_.digest⟩
  intro j hj
  rw [bSrc,show (paddingState base a).mem = a.mem from rfl,done_.mem]
  exact entry.padRead j hj

structure DigestReady (base : BitVec 64) (s out : Arm64.State) : Prop where
  pc : out.pc = base + 0x27c
  code : (program base).CodeLoaded out.mem
  live : out.status = .Running
  mem : out.mem = s.mem
  sp : out.sp = s.sp
  digestAddress : out.readReg64 .x1 = s.readReg64 .x1
  returnAddress : out.readReg64 .x30 = s.readReg64 .x30

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem prepared_loops_paired {base s t n pad h k}
    (entry : PhasesEntry base s n pad h) (entry' : PhasesEntry base t n pad k)
    (positive : 0 < pad) (small : pad < 2^64)
    (sp : s.sp = t.sp) (src : s.readReg64 .x2 = t.readReg64 .x2) :
    ∃ out other, PairedExecution base s t out other ∧ DigestReady base s out ∧ DigestReady base t other := by
  obtain ⟨a,a',first,l,r⟩ := compression_loop_paired entry.loop entry'.loop sp src
  have lCode : (program base).CodeLoaded a.mem := by rw [l.mem]; exact entry.loop.code
  have rCode : (program base).CodeLoaded a'.mem := by rw [r.mem]; exact entry'.loop.code
  have phaseL : a.readReg64 .x6 = BitVec.ofNat 64 pad := l.phase.trans entry.padCount
  have phaseR : a'.readReg64 .x6 = BitVec.ofNat 64 pad := r.phase.trans entry'.padCount
  have nonzero : a.readReg64 .x6 ≠ 0#64 := by
    rw [phaseL]
    intro eq
    have zero := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at zero
    change pad = 0 at zero
    omega
  have switch := padding_phase_paired lCode rCode l.live r.live l.pc r.pc
    (l.stack.trans (sp.trans r.stack.symm)) (phaseL.trans phaseR.symm) nonzero
  have padSrc : (paddingState base a).readReg64 .x2 = (paddingState base a').readReg64 .x2 := by
    simp [paddingState,l.stack,r.stack,sp]
  obtain ⟨b,b',second,u,v⟩ := compression_loop_paired (padding_entry entry l small)
    (padding_entry entry' r small) (l.stack.trans (sp.trans r.stack.symm)) padSrc
  have uCode : (program base).CodeLoaded b.mem := by rw [u.mem]; exact lCode
  have vCode : (program base).CodeLoaded b'.mem := by rw [v.mem]; exact rCode
  have stopL : b.readReg64 .x6 = 0#64 := u.phase.trans (by rfl)
  have stopR : b'.readReg64 .x6 = 0#64 := v.phase.trans (by rfl)
  have exit := phase_gate_paired uCode vCode u.live v.live u.pc v.pc
    (u.stack.trans (l.stack.trans (sp.trans (r.stack.symm.trans v.stack.symm)))) (stopL.trans stopR.symm)
  rw [if_pos stopL] at exit
  have finish {s a b : Arm64.State} {h : Spec.State}
      (l : LoopDone base s a n h)
      (u : LoopDone base (paddingState base a) b pad (compressBlocks s.mem (s.readReg64 .x2) h n))
      (code : (program base).CodeLoaded b.mem) :
      DigestReady base s (b.setPC (base + 0x27c)) := by
    refine ⟨rfl,code,u.live,u.mem.trans l.mem,u.stack.trans l.stack,?_,?_⟩
    · exact (u.stableGpr .x1 (by decide) (by decide) (by decide)).trans
        (show (paddingState base a).readReg64 .x1 = _ from
          l.stableGpr .x1 (by decide) (by decide) (by decide))
    · exact (u.stableGpr .x30 (by decide) (by decide) (by decide)).trans
        (show (paddingState base a).readReg64 .x30 = _ from
          l.stableGpr .x30 (by decide) (by decide) (by decide))
  exact ⟨_,_,first.append (switch.append (second.append exit)),finish l u uCode,finish r v vCode⟩

end Crypto.ARM64.SHA
