import Models.SHA512BlocksImage
import Proofs.SHA512Block.ARM64FeedLoop
import Proofs.SHA512Block.ARM64InputLoop
import Proofs.SHA512Block.ARM64ScheduleLoop

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)
open Crypto.Reference.SHA512Block (State Word)

def loadHashPair (i : Nat) : Arm64.Instr :=
  .ldp .W64 false (feedRegister (2 * i)) (feedRegister (2 * i + 1))
    (.Offset .x0 (BitVec.ofNat 64 (16 * i)))

def roundSetupTail : List Arm64.Instr :=
  [.adr false .x3 812#64, .addSubImm .W64 .ADD .x4 .sp 0#12 false, .moveWide .W64 .MOVZ .x15 10#16 0]

def roundSetup : List Arm64.Instr := (List.range 4).map loadHashPair ++ roundSetupTail

def roundSetupImage := (Crypto.SHA512Blocks.Image.ARM64.drop 27).take 7

theorem roundSetup_decodes :
    checkStraightLine (routineImage roundSetupImage) 0 roundSetup = true := by decide +kernel

private def loadHashPairState (s : Arm64.State) (i : Nat) : Arm64.State :=
  (((s.writeReg64 (feedRegister (2 * i)) (digestWord s (2 * i))).writeReg64
    (feedRegister (2 * i + 1)) (digestWord s (2 * i + 1))).advancePC)

private lemma readFirst (s : Arm64.State) (read : ∀ i : Fin 8,
    s.mem.canRead (hashAddress s + BitVec.ofNat 64 (8 * i.val)) 8 = true) (i : Fin 4) :
    s.mem.canRead (hashAddress s + BitVec.ofNat 64 (16 * i.val)) 8 = true := by
  simpa only [show 8 * (2 * i.val) = 16 * i.val by omega] using read ⟨2 * i.val, by have := i.isLt; omega⟩

private lemma readSecond (s : Arm64.State) (read : ∀ i : Fin 8,
    s.mem.canRead (hashAddress s + BitVec.ofNat 64 (8 * i.val)) 8 = true) (i : Fin 4) :
    s.mem.canRead (hashAddress s + BitVec.ofNat 64 (16 * i.val) + 8#64) 8 = true := by
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add,
    show 16 * i.val + 8 = 8 * (2 * i.val + 1) by omega]
  exact read ⟨2 * i.val + 1, by have := i.isLt; omega⟩

set_option maxHeartbeats 1500000 in
private theorem loadHashPair_effect (s : Arm64.State) (i : Fin 4)
    (read : ∀ j : Fin 8, s.mem.canRead (hashAddress s + BitVec.ofNat 64 (8 * j.val)) 8 = true) :
    Arm64.execInstWithSvc Arm64.noSyscalls (loadHashPair i.val) s = loadHashPairState s i.val := by
  have first := readFirst s read i
  have last := readSecond s read i
  fin_cases i <;>
    simp (config := {decide := true}) [hashAddress, Arm64.State.readReg64, Arm64.RegFile.read,
      BitVec.add_assoc] at first last
  all_goals
    simp (config := {decide := true}) [loadHashPair, loadHashPairState, feedRegister,
      Arm64.execInstWithSvc, Arm64.execLdp, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.Memory.readSized,
      Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, digestWord, hashAddress,
      first, last, BitVec.add_assoc]

private theorem run_append (xs ys : List Arm64.Instr) (s : Arm64.State) :
    runDecoded (xs ++ ys) s = runDecoded ys (runDecoded xs s) := by
  induction xs generalizing s <;> simp_all [runDecoded]

private def hashPrefix (s : Arm64.State) (n : Nat) := runDecoded ((List.range n).map loadHashPair) s

private structure HashPairView (s t : Arm64.State) (n : Nat) : Prop where
  words : ∀ i : Fin 8, i.val < 2 * n → t.readReg64 (feedRegister i.val) = digestWord s i.val
  memory : t.mem = s.mem
  hash : hashAddress t = hashAddress s
  blocks : t.readReg64 .x2 = s.readReg64 .x2
  stack : t.sp = s.sp
  pc : t.pc = s.pc + BitVec.ofNat 64 (4 * n)
  status : t.status = s.status

private structure PairControl (s out : Arm64.State) : Prop where
  memory : out.mem = s.mem
  hash : hashAddress out = hashAddress s
  blocks : out.readReg64 .x2 = s.readReg64 .x2
  stack : out.sp = s.sp
  pc : out.pc = s.pc + 4#64
  status : out.status = s.status

private theorem pairProjects (s : Arm64.State) (i : Fin 4) :
    PairControl s (loadHashPairState s i.val) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals fin_cases i <;> rfl

private theorem pairRead (s : Arm64.State) (i : Fin 4) (j : Fin 8) :
    (loadHashPairState s i.val).readReg64 (feedRegister j.val) =
      (if j.val = 2 * i.val ∨ j.val = 2 * i.val + 1 then digestWord s j.val
      else s.readReg64 (feedRegister j.val)) := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem prefix_effect (s : Arm64.State) (read : ∀ i : Fin 8,
    s.mem.canRead (hashAddress s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (n : Nat) (fit : n ≤ 4) : HashPairView s (hashPrefix s n) n := by
  induction n with
  | zero => exact ⟨fun _ h => by omega, rfl, rfl, rfl, rfl, by simp [hashPrefix, runDecoded], rfl⟩
  | succ n ih =>
    let mid := hashPrefix s n
    let i : Fin 4 := ⟨n, by omega⟩
    have prev := ih (by omega)
    have localRead (j : Fin 8) : mid.mem.canRead (hashAddress mid + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
      rw [show mid.mem = _ from prev.memory, show hashAddress mid = _ from prev.hash]
      exact read j
    have shape : hashPrefix s (n + 1) = loadHashPairState mid n := by
      rw [hashPrefix, List.range_succ, List.map_append, run_append, List.map_singleton]
      exact loadHashPair_effect mid i localRead
    rw [shape]
    have base := pairProjects mid i
    have anchor : ∀ j : Nat, digestWord mid j = digestWord s j := by
      intro j
      rw [digestWord, digestWord, show mid.mem = _ from prev.memory, show hashAddress mid = _ from prev.hash]
    refine ⟨?_, base.memory.trans prev.memory, base.hash.trans prev.hash,
      base.blocks.trans prev.blocks, base.stack.trans prev.stack, ?_, base.status.trans prev.status⟩
    · intro j jFit
      rw [show (loadHashPairState mid n).readReg64 (feedRegister j.val) = _ from pairRead mid i j]
      by_cases wrote : j.val = 2 * n ∨ j.val = 2 * n + 1
      · simp only [i, if_pos wrote, anchor]
      · rw [if_neg wrote]
        exact prev.words j (by omega)
    · change (loadHashPairState mid n).pc = _
      rw [show (loadHashPairState mid n).pc = mid.pc + 4#64 from base.pc, show mid.pc = _ from prev.pc,
        Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

structure RoundSetupView (s out : Arm64.State) : Prop where
  memory : out.mem = s.mem
  status : out.status = s.status
  hash : workingState out = inputHash s
  table : out.readReg64 .x3 = s.pc + 828#64
  counter : out.readReg64 .x15 = 10#64
  schedule : out.readReg64 .x4 = s.sp
  hashPtr : hashAddress out = hashAddress s
  stack : out.sp = s.sp
  pc : out.pc = s.pc + 28#64

private theorem tail_shape (s : Arm64.State) :
    runDecoded roundSetupTail s =
      (((s.writeReg64 .x3 (s.pc + 812#64)).writeReg64 .x4 s.sp).writeReg64 .x15 10#64).setPC (s.pc + 12#64) := by
  simp (config := {decide := true}) [roundSetupTail, runDecoded, Arm64.execInstWithSvc,
    Arm64.execMoveWide, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.setPC, Arm64.State.advancePC,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.write, BitVec.add_assoc, Crypto.ARM64.Imported.addWithCarry64_add]

private theorem tail_working (s : Arm64.State) :
    workingState (((s.writeReg64 .x3 (s.pc + 812#64)).writeReg64 .x4 s.sp).writeReg64 .x15 10#64
      |>.setPC (s.pc + 12#64)) = workingState s := rfl

private theorem equalityOfWords (s t : Arm64.State)
    (words : ∀ i : Fin 8, t.readReg64 (feedRegister i.val) = digestWord s i.val) :
    workingState t = inputHash s := by
  unfold workingState inputHash
  congr 1
  all_goals first | exact words ⟨0, by decide⟩ | exact words ⟨1, by decide⟩ |
    exact words ⟨2, by decide⟩ | exact words ⟨3, by decide⟩ | exact words ⟨4, by decide⟩ |
    exact words ⟨5, by decide⟩ | exact words ⟨6, by decide⟩ | exact words ⟨7, by decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem roundSetup_effect (s : Arm64.State) (read : ∀ i : Fin 8,
    s.mem.canRead (hashAddress s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    RoundSetupView s (runDecoded roundSetup s) := by
  let mid := hashPrefix s 4
  have loaded : HashPairView s mid 4 := prefix_effect s read 4 (by decide)
  have words := equalityOfWords s mid (fun i => loaded.words i i.isLt)
  rw [roundSetup, run_append]
  change RoundSetupView s (runDecoded roundSetupTail mid)
  rw [tail_shape]
  refine ⟨loaded.memory, loaded.status, (tail_working mid).trans words, ?_, rfl,
    loaded.stack, loaded.hash, loaded.stack, ?_⟩
  · change mid.pc + 812#64 = _
    rw [show mid.pc = s.pc + 16#64 from loaded.pc, BitVec.add_assoc]
    rfl
  · change mid.pc + 12#64 = _
    rw [show mid.pc = s.pc + 16#64 from loaded.pc, BitVec.add_assoc]
    rfl

end Crypto.SHA512Block.ARM64
