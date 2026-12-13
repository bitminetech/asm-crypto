import Proofs.ChaCha20.ARM64Replay
import Proofs.ARM64.ImportedCellFrame
import Proofs.ARM64.ImportedFetchExecution

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_canRead writeWords_canWrite writeWords_outside)
open EthLib.Cryptography.ChaCha20Poly1305 (State initialState)

def key (cpu : Arm64.State) := cpu.readReg64 .x0
def counterPtr (cpu : Arm64.State) := cpu.readReg64 .x1
def counter (cpu : Arm64.State) := cpu.mem.read32 (counterPtr cpu)
def nonce (cpu : Arm64.State) := cpu.readReg64 .x2
def destination (cpu : Arm64.State) := cpu.readReg64 .x3

structure BlockEntry (cpu : Arm64.State) : Prop where
  live : cpu.status = .Running
  aligned : cpu.spAligned = true
  stackRead : ∀ i < 4, cpu.mem.canRead (frameBase cpu + BitVec.ofNat 64 (8 * i)) 8 = true
  stackWrite : ∀ i < 4, cpu.mem.canWrite (frameBase cpu + BitVec.ofNat 64 (8 * i)) 8 = true
  keyRead : ∀ i < 8, cpu.mem.canRead (wordAddress (key cpu) i) 4 = true
  counterRead : cpu.mem.canRead (counterPtr cpu) 4 = true
  nonceRead : ∀ i < 3, cpu.mem.canRead (wordAddress (nonce cpu) i) 4 = true
  keySeparate : ∀ i < 32, 32 ≤ (key cpu + BitVec.ofNat 64 i - frameBase cpu).toNat
  counterSeparate : ∀ i < 4, 32 ≤ (counterPtr cpu + BitVec.ofNat 64 i - frameBase cpu).toNat
  nonceSeparate : ∀ i < 12, 32 ≤ (nonce cpu + BitVec.ofNat 64 i - frameBase cpu).toNat
  outputWrite : ∀ i < 16, cpu.mem.canWrite (wordAddress (destination cpu) i) 4 = true

def runBlock (cpu : Arm64.State) : Arm64.State :=
  let afterSave := runDecoded saveCode cpu
  let afterLoad := runDecoded loadCode afterSave
  let afterRounds := runLoop 10 afterLoad
  let afterFeed := runDecoded feedCode afterRounds
  let afterStores := runDecoded storesCode afterFeed
  runDecoded returnCode afterStores

private theorem aligns_frame (cpu : Arm64.State) (aligned : cpu.spAligned = true) :
    (frameBase cpu &&& 15#64 == 0#64) = true := by
  have low (p : Address) : (p &&& 15#64).toNat = p.toNat % 16 := by
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod p.toNat 4
  have before := congrArg BitVec.toNat (beq_iff_eq.mp aligned)
  rw [low] at before
  change cpu.sp.toNat % 16 = 0 at before
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  rw [low, frameBase, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64)]
  change (2 ^ 64 - 32 + cpu.sp.toNat) % 16 = 0
  omega

private theorem saved_key_bytes (cpu : Arm64.State) (base : Address) (n : Nat)
    (separate : ∀ i < n, 32 ≤ (base + BitVec.ofNat 64 i - frameBase cpu).toNat) :
    readBytes (savedMemory cpu) base n = readBytes cpu.mem base n := by
  apply Vector.ext
  intro i hi
  have keep : (savedMemory cpu).cells (base + BitVec.ofNat 64 i) =
      cpu.mem.cells (base + BitVec.ofNat 64 i) := by
    apply writeWords_outside
    exact separate i hi
  simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, keep]

structure BlockResult (cpu out : Arm64.State) : Prop where
  output : readBytes out.mem (destination cpu) 64 =
    Crypto.Reference.chacha20Block (readBytes cpu.mem (key cpu) 32) (UInt32.ofBitVec (counter cpu))
      (readBytes cpu.mem (nonce cpu) 12)
  status : out.readReg64 .x0 = 0#64
  returns : out.pc = cpu.readReg64 .lr
  stack : out.sp = cpu.sp
  running : out.status = .Running
  savedRegisters : nonvolatile out = nonvolatile cpu
  canRead : ∀ a n, cpu.mem.canRead a n = true → out.mem.canRead a n = true
  canWrite : ∀ a n, out.mem.canWrite a n = cpu.mem.canWrite a n
  exterior : ∀ a, 32 ≤ (a - frameBase cpu).toNat → 64 ≤ (a - destination cpu).toNat →
    out.mem.cells a = cpu.mem.cells a

private theorem stableMem {a b : Arm64.State} (h : stable a = stable b) : a.mem = b.mem :=
  (show (stable a).mem = (stable b).mem from congrArg Arm64.State.mem h)

private theorem loopMem {a b : Arm64.State} (h : controlStable a = controlStable b) : a.mem = b.mem :=
  (show (controlStable a).mem = (controlStable b).mem from congrArg Arm64.State.mem h)

private theorem stableSp {a b : Arm64.State} (h : stable a = stable b) : a.sp = b.sp :=
  (show (stable a).sp = (stable b).sp from congrArg Arm64.State.sp h)

private theorem loopSp {a b : Arm64.State} (h : controlStable a = controlStable b) : a.sp = b.sp :=
  (show (controlStable a).sp = (controlStable b).sp from congrArg Arm64.State.sp h)

private theorem stableStatus {a b : Arm64.State} (h : stable a = stable b) : a.status = b.status :=
  (show (stable a).status = (stable b).status from congrArg Arm64.State.status h)

private theorem loopStatus {a b : Arm64.State} (h : controlStable a = controlStable b) : a.status = b.status :=
  (show (controlStable a).status = (controlStable b).status from congrArg Arm64.State.status h)

private theorem keepsLink {before after : Arm64.State} (h : nonvolatile after = nonvolatile before) :
    after.readReg64 .lr = before.readReg64 .lr :=
  congrFun h 12

private theorem save_slot (cpu : Arm64.State) (i : Nat) (inside : i < 4) :
    (savedMemory cpu).read64 (frameBase cpu + BitVec.ofNat 64 (8 * i)) = savedArgument cpu i :=
  writeWords_word cpu.mem (frameBase cpu) (savedArgument cpu) 4 i inside (by decide)

private theorem saved_mem_read (cpu : Arm64.State) (base : Address) (n : Nat)
    (h : ∀ i < n, cpu.mem.canRead (wordAddress base i) 4 = true) :
    ∀ i < n, (savedMemory cpu).canRead (wordAddress base i) 4 = true :=
  fun i hi => writeWords_canRead _ _ _ _ _ _ (h i hi)

attribute [local irreducible] runDecoded runLoop

def blockPath : List Arm64.Instr :=
  (saveCode ++ loadCode) ++ loopPath 10 ++ (feedCode ++ storesCode ++ returnCode)

set_option maxRecDepth 32768 in
theorem block_path_bound : blockPath.length = 1052 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
private theorem block_effect (cpu : Arm64.State) (entry : BlockEntry cpu) :
    BlockResult cpu (runBlock cpu) ∧
      (∀ base, cpu.pc = base → BlockLoaded base cpu.mem →
        ∃ events, Replay base cpu blockPath events (runBlock cpu)) := by
  let a := runDecoded saveCode cpu
  let b := runDecoded loadCode a
  let c := runLoop 10 b
  let d := runDecoded feedCode c
  let e := runDecoded storesCode d
  let out := runDecoded returnCode e
  have aeq : a = ((cpu.writeReg64 .sp (frameBase cpu)).setMem (savedMemory cpu)).setPC (cpu.pc + 12#64) :=
    save_effect _ (aligns_frame _ entry.aligned) entry.stackWrite
  have spA : a.sp = frameBase cpu := by rw [aeq]; cases cpu; rfl
  have memA : a.mem = savedMemory cpu := by simp [aeq, Arm64.State.setPC]
  have statusA : a.status = .Running := by simpa [aeq] using entry.live
  have regA (r : BitVec 5) : a.readReg64 (.gpr r) = cpu.readReg64 (.gpr r) := by
    rw [aeq, reg_set_pc, reg_set_mem]
    cases cpu
    rfl
  have nvA : nonvolatile a = nonvolatile cpu := by funext i; exact regA _
  have keyA : a.readReg64 .x0 = key cpu := regA _
  have nonceA : a.readReg64 .x2 = nonce cpu := regA _
  have ctrA : a.readReg64 .x1 = counterPtr cpu := regA _
  have counterGrant := writeWords_canRead cpu.mem (frameBase cpu) (savedArgument cpu) 4
    (counterPtr cpu) 4 entry.counterRead
  have counterSaved : (savedMemory cpu).read32 (counterPtr cpu) = counter cpu := by
    have stable (i : Nat) (hi : i < 4) :
        (savedMemory cpu).cells (counterPtr cpu + BitVec.ofNat 64 i) =
          cpu.mem.cells (counterPtr cpu + BitVec.ofNat 64 i) :=
      writeWords_outside _ _ _ _ _ (entry.counterSeparate i hi)
    have c0 : (savedMemory cpu).cells (counterPtr cpu) = cpu.mem.cells (counterPtr cpu) := by
      simpa using stable 0 (by decide)
    have c1 := stable 1 (by decide)
    have c2 := stable 2 (by decide)
    have c3 := stable 3 (by decide)
    simp [counter, Arm64.Memory.read32, Arm64.Memory.read8, c0, c1, c2, c3]
  have keyGrants := saved_mem_read _ _ _ entry.keyRead
  have nonceGrants := saved_mem_read _ _ _ entry.nonceRead
  have load := load_effect a (by simpa only [memA, keyA, wordAddress] using keyGrants)
    (by simpa only [memA, ctrA, savedMemory] using counterGrant)
    (by simpa only [memA, nonceA, wordAddress] using nonceGrants)
  change readWords b = _ ∧ stable b = _ ∧ nonvolatile b = _ ∧ b.readReg64 .x16 = _ ∧ b.pc = _ at load
  have spin := loop_effect 10 (by decide) b load.2.2.2.1
  change readWords c = _ ∧ c.pc = _ ∧ c.readReg64 .x16 = _ ∧
    controlStable c = _ ∧ nonvolatile c = _ at spin
  have memC := (loopMem spin.2.2.2.1).trans ((stableMem load.2.1).trans memA)
  have spC := (loopSp spin.2.2.2.1).trans ((stableSp load.2.1).trans spA)
  have statusC := (loopStatus spin.2.2.2.1).trans ((stableStatus load.2.1).trans statusA)
  have kC : savedKey c = key cpu := by
    simpa only [savedKey, memC, spC, Nat.mul_zero, BitVec.add_zero] using save_slot cpu 0 (by decide)
  have nC : savedNonce c = nonce cpu := by
    simpa only [savedNonce, memC, spC, Nat.reduceMul] using save_slot cpu 2 (by decide)
  have aC : savedOutput c = destination cpu := by
    simpa only [savedOutput, memC, spC, Nat.reduceMul] using save_slot cpu 3 (by decide)
  have ctrC : savedCounterAddress c = counterPtr cpu := by
    simpa only [savedCounterAddress, memC, spC, Nat.reduceMul] using save_slot cpu 1 (by decide)
  have counterC : savedCounter c = counter cpu := by
    rw [savedCounter, ctrC, memC, counterSaved]
  have feed := feed_effect c
    (by simpa only [Arm64.State.spAligned, spC] using aligns_frame _ entry.aligned)
    (fun i hi => by
      rw [memC, spC]
      exact writeWords_canRead _ _ _ _ _ _ (entry.stackRead i hi))
    (by simpa only [memC, kC] using keyGrants)
    (by simpa only [memC, ctrC, savedMemory] using counterGrant) (by simpa only [memC, nC] using nonceGrants)
  change readWords d = _ ∧ stable d = _ ∧ nonvolatile d = _ ∧ d.readReg64 .x16 = _ ∧ d.pc = _ at feed
  have memD := (stableMem feed.2.1).trans memC
  have spD := (stableSp feed.2.1).trans spC
  have statusD := (stableStatus feed.2.1).trans statusC
  have outputPointer := feed.2.2.2.1.trans aC
  have stores := stores_effect d (fun i hi => by
    rw [outputPointer, memD]
    simpa only [savedMemory, writeWords_canWrite] using entry.outputWrite i hi)
  change e = _ at stores
  have memE : e.mem = storeWords (destination cpu) (outputWord d) (savedMemory cpu) 16 := by
    rw [stores]
    simp [outputMemory, outputPointer, memD, Arm64.State.setPC]
  have spE : e.sp = frameBase cpu := by simp [stores, spD, Arm64.State.setPC]
  have statusE : e.status = .Running := by simp [stores, statusD]
  have nvD := feed.2.2.1.trans (spin.2.2.2.2.trans (load.2.2.1.trans nvA))
  have nvE : nonvolatile e = nonvolatile cpu := by simp only [stores, nv_set_pc, nv_set_mem, nvD]
  have outEq : out = ((e.writeReg64 .x0 0#64).writeReg64 .sp (e.sp + 32#64)).setPC (e.readReg64 .lr) := return_effect _
  have memOut : out.mem = e.mem := by rw [outEq]; cases e; rfl
  have nvOut : nonvolatile out = nonvolatile cpu := by
    rw [outEq, nv_set_pc, ← nvE]
    have spUnchanged : nonvolatile ((e.writeReg64 .x0 0#64).writeReg64 .sp (e.sp + 32#64)) =
        nonvolatile (e.writeReg64 .x0 0#64) := by
      funext i
      rfl
    rw [spUnchanged]
    exact nv_write_gpr e 0#5 _ (by decide)
  change BlockResult cpu out ∧ _
  refine ⟨⟨?_, ?_, by rw [outEq, pc_set_pc, keepsLink nvE], ?_, by simp [outEq, statusE], nvOut, ?_, ?_, ?_⟩, ?_⟩
  · rw [memOut, memE]
    have state : readWords d =
        Vector.zipWith (· + ·)
          (rounds 10 (initialState (readBytes cpu.mem (key cpu) 32) (UInt32.ofBitVec (counter cpu))
            (readBytes cpu.mem (nonce cpu) 12)))
          (initialState (readBytes cpu.mem (key cpu) 32) (UInt32.ofBitVec (counter cpu))
            (readBytes cpu.mem (nonce cpu) 12)) := by
      rw [feed.1, spin.1, load.1, memA, keyA, nonceA, ctrA, counterSaved, counterC, memC, kC, nC, read_initial]
      rw [saved_key_bytes _ _ _ entry.keySeparate,
        saved_key_bytes _ _ _ entry.nonceSeparate]
    rw [block_from_rounds, ← state]
    apply read_serialized
    intro i
    rw [storeWords_read _ _ _ _ (by decide) _ i.isLt]
    change outputWord d i.val = ((Vector.ofFn fun j => UInt32.ofBitVec (d.readReg32 (slotReg j)))[i.val]).toBitVec
    rw [Vector.getElem_ofFn]
    rfl
  · rw [outEq]
    rw [reg_set_pc]
    change (e.writeReg64 .x0 0#64).readReg64 .x0 = _
    simp [Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write]
  · rw [outEq]
    simpa [Arm64.State.setPC, Arm64.State.writeReg64, spE, frameBase] using BitVec.sub_add_cancel cpu.sp 32#64
  · intro addr n canRead
    rw [memOut, memE]
    exact storeWords_canRead _ _ _ _ _ _
      (writeWords_canRead _ _ _ _ _ _ canRead)
  · intro addr n
    rw [memOut, memE, storeWords_canWrite]
    exact writeWords_canWrite _ _ _ _ _ _
  · intro addr frameOutside outputOutside
    rw [memOut, memE, storeWords_outside _ _ _ _ (by decide) _ outputOutside]
    exact writeWords_outside _ _ _ _ _ frameOutside

  · intro base start loaded
    have statusB := (stableStatus load.2.1).trans statusA
    have startAt : cpu.pc = base + BitVec.ofNat 64 0 := by simpa using start
    have pcA : a.pc = cpu.pc + 12#64 := by simp [aeq]
    have setup : (runDecoded (saveCode ++ loadCode) cpu).status = .Running := by
      rw [run_append]
      exact statusB
    obtain ⟨beginning, beginningPath, loadedB⟩ := block_fragment_replay fragments_checked.1 startAt (by decide +kernel) loaded setup
    rw [run_append] at beginningPath loadedB
    have pcB : b.pc = base + BitVec.ofNat 64 roundStart := by
      rw [load.2.2.2.2, pcA, start]
      simp only [BitVec.add_assoc]
      rfl
    obtain ⟨bodyEvents, bodyPath, loadedC⟩ :=
      loop_replay 10 (by decide) b pcB statusB load.2.2.2.1 loadedB
    have pcC : c.pc = base + BitVec.ofNat 64 feedStart := by
      rw [spin.2.1, pcB]
      change base + 84#64 + 392#64 = base + 476#64
      rw [BitVec.add_assoc]
      rfl
    have endLive : (runDecoded (feedCode ++ storesCode ++ returnCode) c).status = .Running := by
      rw [run_append, run_append]
      change out.status = .Running
      simp [outEq, statusE]
    obtain ⟨endEvents, endPath, _⟩ := block_fragment_replay fragments_checked.2.2 pcC (by decide +kernel) loadedC endLive
    rw [run_append, run_append] at endPath
    exact ⟨_, (beginningPath.append bodyPath).append endPath⟩

theorem block_serial (cpu : Arm64.State) (entry : BlockEntry cpu) :
    BlockResult cpu (runBlock cpu) := (block_effect cpu entry).1

theorem block_replay_prefix {base : Address} (cpu : Arm64.State) (entry : BlockEntry cpu)
    (start : cpu.pc = base) (loaded : BlockLoaded base cpu.mem) :
    ∃ events, Replay base cpu blockPath events (runBlock cpu) :=
  (block_effect cpu entry).2 base start loaded

theorem block_replay {base : Address} (cpu : Arm64.State) (entry : BlockEntry cpu)
    (start : cpu.pc = base) (loaded : (program base).CodeLoaded cpu.mem) :
    ∃ events, Replay base cpu blockPath events (runBlock cpu) :=
  block_replay_prefix cpu entry start (block_loaded_of_full loaded)

end Crypto.ChaCha20.ARM64
