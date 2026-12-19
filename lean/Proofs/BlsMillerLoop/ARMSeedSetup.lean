import Proofs.BlsMillerLoop.ARMSeedTrace

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Arm64 (Instr)

def seedDest (acc : Bool) (s : Arm64.State) : Word := if acc then s.readReg64 .x19 else s.readReg64 .x25 + 480#64
def oneSite (acc : Bool) : Nat := if acc then 220 else 156
def poolAddr (base : Word) : Word := base + BitVec.ofInt 64 arm64OneDelta
def clearCount (acc : Bool) : Nat := if acc then 66 else 6
def limbWidth (acc : Bool) : Word := if acc then 12#64 else 12#64
def clearWidth (acc : Bool) : Word := if acc then 4#64 else 4#64

def xySetup : List Instr := [addImm .x11 .x25 0,addImm .x12 .x25 288]
def limbSetup (acc : Bool) : List Instr :=
  [.adr false .x11 (BitVec.ofInt 64 (arm64OneDelta - (oneSite acc : Int) - 56)),
    addImm .x11 .x11 56,if acc then addImm .x12 .x19 0 else addImm .x12 .x25 480]
def clearSetup (acc : Bool) : List Instr :=
  [if acc then addImm .x12 .x19 48 else addImm .x12 .x25 528]

theorem SeedBlock.thenBlock {s t u : Arm64.State} {i j : Word} {m n : Arm64.Memory}
    (h : SeedBlock s t i m) (g : SeedBlock t u j n) : SeedBlock s u (i+j) n :=
  ⟨h.kept.trans g.kept,g.stack.trans h.stack,by rw [g.pc,h.pc,BitVec.add_assoc],
    g.live.trans h.live,g.mem⟩

theorem Carried.dest {s t : Arm64.State} (h : Carried s t) (acc : Bool) :
    seedDest acc t = seedDest acc s := by
  cases acc
  · exact congrArg (· + 480#64) h.x25
  · exact h.x19

theorem prepare_xy (s : Arm64.State) :
    let t := runDecoded (xySetup) s
    SeedBlock s t 8#64 (memory s) ∧ pairSource t = s.readReg64 .x25 ∧ pairTarget t = s.readReg64 .x25 + 288#64 := by
  dsimp only
  all_goals refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [xySetup,memory,
      pairSource,pairTarget,addImm,runDecoded,Arm64.execInstWithSvc,Arm64.evalAddSub,
      addWithCarry64_add,Arm64.State.readReg,Arm64.State.readReg64,Arm64.State.writeReg,
      Arm64.State.writeReg64,Arm64.State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,BitVec.add_assoc]

theorem prepare_limb (s : Arm64.State) (acc : Bool) (base : Word) (pc : s.pc = base + BitVec.ofNat 64 (oneSite acc)) :
    let t := runDecoded (limbSetup acc) s
    SeedBlock s t (limbWidth acc) (memory s) ∧ pairSource t = poolAddr base ∧ pairTarget t = seedDest acc s := by
  cases acc <;> dsimp only
  all_goals refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [limbSetup,memory,seedDest,limbWidth,
      pairSource,pairTarget,addImm,runDecoded,Arm64.execInstWithSvc,Arm64.evalAddSub,
      addWithCarry64_add,Arm64.State.readReg,Arm64.State.readReg64,Arm64.State.writeReg,
      Arm64.State.writeReg64,Arm64.State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,pc,poolAddr,oneSite,BitVec.add_assoc]

theorem prepare_clear (s : Arm64.State) (acc : Bool) :
    let t := runDecoded (clearSetup acc) s
    SeedBlock s t (clearWidth acc) (memory s) ∧ pairTarget t = seedDest acc s + 48#64 := by
  cases acc <;> dsimp only
  all_goals refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [clearSetup,memory,seedDest,clearWidth,
      pairTarget,addImm,runDecoded,Arm64.execInstWithSvc,Arm64.evalAddSub,
      addWithCarry64_add,Arm64.State.readReg,Arm64.State.readReg64,Arm64.State.writeReg,
      Arm64.State.writeReg64,Arm64.State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,BitVec.add_assoc]

#print axioms SeedBlock.thenBlock
#print axioms Carried.dest
#print axioms prepare_xy
#print axioms prepare_limb
#print axioms prepare_clear

end Crypto.BlsMillerLoop.ARM64
