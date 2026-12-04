import Proofs.X25519.ARM64EntryChain

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (enter_caller reserveLocals)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem writeWords_outside)
open Crypto.X25519.Add.ARM64 (readWords)

def prologue (s : Arm64.State) : Arm64.State := runDecoded saveFrame s

structure PrologueEffect (s : Arm64.State) : Prop where
  memory : (prologue s).mem = frameMem s 96
  stack : (prologue s).sp = s.sp - 608
  pc : (prologue s).pc = s.pc + 32
  live : (prologue s).status = s.status
  scalar : (prologue s).readReg64 .x0 = s.readReg64 .x0
  coordinate : (prologue s).readReg64 .x1 = s.readReg64 .x1
  destination : (prologue s).readReg64 .x2 = s.readReg64 .x2

theorem prologue_effect (s : Arm64.State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (canWrite : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    PrologueEffect s := by
  have state : prologue s = reserveLocals (enteredState s 96#64) 512 := enter_caller s 512 aligned frameAligned canWrite
  constructor <;> rw [state]
  all_goals simp (config := {decide := true}) [reserveLocals, enteredState, Arm64.State.setMem,
    Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.advancePC, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem PrologueEffect.keeps_bytes {s : Arm64.State} (effect : PrologueEffect s) (p : BitVec 64)
    (apart : 96 ≤ (p - (s.sp - 96#64)).toNat) :
    (prologue s).mem.cells p = s.mem.cells p := by
  rw [effect.memory, frameMem]
  exact writeWords_outside _ _ _ _ _ apart

theorem PrologueEffect.keeps_words {s : Arm64.State} (effect : PrologueEffect s) (p : BitVec 64)
    (apart : ∀ j < 32, 96 ≤ ((p + BitVec.ofNat 64 j) - (s.sp - 96#64)).toNat) :
    readWords (prologue s).mem p = readWords s.mem p := by
  apply Crypto.X25519.Invert.ARM64.readWords_of_cells
  intro j fit
  exact effect.keeps_bytes _ (apart j fit)

end Crypto.X25519.Ladder.ARM64
