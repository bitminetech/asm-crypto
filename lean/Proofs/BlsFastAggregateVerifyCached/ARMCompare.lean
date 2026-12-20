import Proofs.BlsFastAggregateVerifyCached.ARMStatus
import Proofs.BlsKeyCacheFill.Comparison

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64

open Crypto.BlsKeyCacheFill (Word compareAt difference)

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (addImm)
open Arm64 (State Instr)
set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

def compareStart : List Instr := [addImm .x13 .x28 8,addImm .x14 .x27 0,.moveWide .W64 .MOVZ .x15 0 0]
def comparePair : List Instr := [.ldp .W64 false .x9 .x10 (.PostIndex .x13 16),
  .ldp .W64 false .x11 .x12 (.PostIndex .x14 16),
  .logicalShift .W64 .EOR .x9 .x9 .x11 .LSL 0,.logicalShift .W64 .EOR .x10 .x10 .x12 .LSL 0,
  .logicalShift .W64 .ORR .x15 .x15 .x9 .LSL 0,.logicalShift .W64 .ORR .x15 .x15 .x10 .LSL 0]
def compareEnd : List Instr := [.addSubImm .W64 .SUBS .xzr .x15 0 false,.bCond .NE 20]


open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)
open Crypto.BlsFastAggregateVerifyCached.Image

def compareKey := compareStart ++ comparePair ++ comparePair ++ comparePair ++ compareEnd

theorem compare_checked : checkStraightLine (routineImage arm64Instructions) 300 compareKey = true := by
  decide +kernel


open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (addImm run_append)
open Arm64 (State)
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

structure Compared (s t : State) (lo hi acc : Word) (n : Word) : Prop where
  pc : t.pc = s.pc + n
  memory : t.mem = s.mem
  live : t.status = s.status
  stack : t.sp = s.sp
  keys : t.readReg64 .x19 = s.readReg64 .x19
  index : t.readReg64 .x20 = s.readReg64 .x20
  bound : t.readReg64 .x21 = s.readReg64 .x21
  cache : t.readReg64 .x22 = s.readReg64 .x22
  key : t.readReg64 .x27 = s.readReg64 .x27
  entry : t.readReg64 .x28 = s.readReg64 .x28
  signature : t.readReg64 .x23 = s.readReg64 .x23
  work : t.readReg64 .x24 = s.readReg64 .x24
  output : t.readReg64 .x25 = s.readReg64 .x25
  remaining : t.readReg64 .x26 = s.readReg64 .x26
  platform : t.readReg64 .x18 = s.readReg64 .x18
  vectors : t.vregs = s.vregs
  fpsr : t.fpsr = s.fpsr
  tp : t.tpidrEl0 = s.tpidrEl0
  lhs : t.readReg64 .x13 = lo
  rhs : t.readReg64 .x14 = hi
  diff : t.readReg64 .x15 = acc

theorem compare_initial (s : State) :
    Compared s (runDecoded compareStart s) (s.readReg64 .x28+8#64) (s.readReg64 .x27) 0#64 12#64 := by
  constructor <;> simp (config := {decide := true}) [compareStart,runDecoded,addImm,
    Arm64.execInstWithSvc,Arm64.execMoveWide,Arm64.execAddSubImm,Arm64.evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,Arm64.RegFile.read,
    Arm64.RegFile.write,State.advancePC,BitVec.add_assoc,addWithCarry64_add]

def compareTwo (m : Arm64.Memory) (lo hi acc : Word) :=
  acc ||| (m.read64 lo ^^^ m.read64 hi) ||| (m.read64 (lo+8#64) ^^^ m.read64 (hi+8#64))

theorem compare_pair (s : State)
    (a : s.mem.canRead (s.readReg64 .x13) 8 = true)
    (b : s.mem.canRead (s.readReg64 .x13+8#64) 8 = true)
    (c : s.mem.canRead (s.readReg64 .x14) 8 = true)
    (d : s.mem.canRead (s.readReg64 .x14+8#64) 8 = true) :
    Compared s (runDecoded comparePair s) (s.readReg64 .x13 + 16#64) (s.readReg64 .x14 + 16#64)
      (compareTwo s.mem (s.readReg64 .x13) (s.readReg64 .x14) (s.readReg64 .x15)) 24#64 := by
  simp (config := {decide := true}) [State.readReg64, Arm64.RegFile.read] at a b c d
  constructor <;> simp (config := {decide := true}) [comparePair,compareTwo,runDecoded,Arm64.execInstWithSvc,
    Arm64.execLdp,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,
    Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,Arm64.RegFile.read,
    Arm64.RegFile.write,State.advancePC,Arm64.Memory.readSized,BitVec.add_assoc,a,b,c,d]



open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (addImm run_append)
open Arm64 (State)
open Crypto.BlsFpNeg.ARM64 (readWords)
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000

theorem Compared.stepPair {s t : State} {a b c n : Word} (h : Compared s t a b c n)
    (a₁ : s.mem.canRead a 8 = true) (a₂ : s.mem.canRead (a+8#64) 8 = true)
    (b₁ : s.mem.canRead b 8 = true) (b₂ : s.mem.canRead (b+8#64) 8 = true) :
    Compared s (runDecoded comparePair t) (a+16#64) (b+16#64) (compareTwo s.mem a b c) (n+24#64) := by
  have k := compare_pair t (by rw [h.memory,h.lhs];exact a₁) (by rw [h.memory,h.lhs];exact a₂)
    (by rw [h.memory,h.rhs];exact b₁) (by rw [h.memory,h.rhs];exact b₂)
  rw [h.lhs,h.rhs,h.diff,h.memory] at k
  exact ⟨by rw [k.pc,h.pc,BitVec.add_assoc],k.memory.trans h.memory,k.live.trans h.live,
    k.stack.trans h.stack,k.keys.trans h.keys,k.index.trans h.index,k.bound.trans h.bound,
    k.cache.trans h.cache,k.key.trans h.key,k.entry.trans h.entry,
    k.signature.trans h.signature,
    k.work.trans h.work,
    k.output.trans h.output,
    k.remaining.trans h.remaining,
    k.platform.trans h.platform,
    k.vectors.trans h.vectors,
    k.fpsr.trans h.fpsr,
    k.tp.trans h.tp,k.lhs,k.rhs,k.diff⟩

def HasKey (m : Arm64.Memory) (p : Word) := ∀ i : Nat, i < 6 →
  m.canRead (p+BitVec.ofNat 64 (8 * i)) 8 = true

def comparison := compareStart ++ comparePair ++ comparePair ++ comparePair

theorem compare_all (s : State) (a : HasKey s.mem (s.readReg64 .x28+8#64)) (b : HasKey s.mem (s.readReg64 .x27)) :
    Compared s (runDecoded comparison s) (s.readReg64 .x28+56#64) (s.readReg64 .x27+48#64)
      (compareAt s.mem (s.readReg64 .x28) (s.readReg64 .x27)) 84#64 := by
  simp only [comparison,run_append]
  have h0 := compare_initial s
  have h1 := h0.stepPair
    (by simpa [BitVec.add_assoc] using a 0 (by decide))
    (by simpa [BitVec.add_assoc] using a 1 (by decide))
    (by simpa [BitVec.add_assoc] using b 0 (by decide))
    (by simpa [BitVec.add_assoc] using b 1 (by decide))
  have h2 := h1.stepPair
    (by simpa [BitVec.add_assoc] using a 2 (by decide))
    (by simpa [BitVec.add_assoc] using a 3 (by decide))
    (by simpa [BitVec.add_assoc] using b 2 (by decide))
    (by simpa [BitVec.add_assoc] using b 3 (by decide))
  have h3 := h2.stepPair
    (by simpa [BitVec.add_assoc] using a 4 (by decide))
    (by simpa [BitVec.add_assoc] using a 5 (by decide))
    (by simpa [BitVec.add_assoc] using b 4 (by decide))
    (by simpa [BitVec.add_assoc] using b 5 (by decide))
  simpa [compareTwo,compareAt,difference,readWords,BitVec.add_assoc] using h3

theorem compare_end (s : State) :
    runDecoded compareEnd s =
      (s.setPState (Arm64.AddWithCarry64 (s.readReg64 .x15) (18446744073709551615#64) true).2).setPC
        (s.pc + if s.readReg64 .x15 = 0#64 then 8#64 else 24#64) := by
  have zero (x : BitVec 64) : (Arm64.AddWithCarry64 x (18446744073709551615#64) true).2.z = (x == 0#64) := by
    change ((Arm64.AddWithCarry64 x (18446744073709551615#64) true).1 == 0#64) = _
    exact congrArg (fun y => y == 0#64) ((addWithCarry64_sub x 0#64).trans (BitVec.sub_zero _))
  simp (config := {decide := true}) [compareEnd,runDecoded,Arm64.execInstWithSvc,Arm64.execAddSubImm,
    Arm64.evalAddSub,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
    State.setPState,Arm64.RegFile.read,State.setPC,State.advancePC,
    Arm64.ConditionHolds,zero,BitVec.add_assoc]
  split <;> rfl

#print axioms compare_checked
#print axioms compare_initial
#print axioms compare_pair
#print axioms Compared.stepPair
#print axioms compare_all
#print axioms compare_end

end Crypto.BlsFastAggregateVerifyCached.ARM64
