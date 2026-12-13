import Proofs.Ed25519Verify.ARM64KeyGate
import Proofs.Ed25519Sub.ARM64Arithmetic
import Reference.Ed25519ScalarAdd

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.X25519.Add (Words ofLE_words)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.Curve25519Sub (subLimbs subWord)
open Crypto.ChaCha20.ARM64 (execute)
open EthLib.Base.ByteOrder (ofLE)
open private armSubWord from Proofs.Ed25519Sub.ARM64Arithmetic

private def ldp (first second base : Reg) (off : BitVec 64) : Instr :=
  .ldp .W64 false first second (.Offset base off)

def orderLoad : List Instr :=
  [ldp .x9 .x10 .x21 32, ldp .x11 .x12 .x21 48, .adr false .x13 0x1598#64,
    ldp .x14 .x15 .x13 0, ldp .x16 .x17 .x13 16]

def orderCheck : List Instr :=
  [.addSubShift .W64 .SUBS .xzr .x9 .x14 .LSL 0,
    .addSubCarry .W64 .SUBS .xzr .x10 .x15,
    .addSubCarry .W64 .SUBS .xzr .x11 .x16,
    .addSubCarry .W64 .SUBS .xzr .x12 .x17]

def orderJump : Instr := .bCond .CS 268

set_option maxRecDepth 12000 in
theorem order_decodes :
    ((List.range 10).mapM fun i => decodeAt program (72 + 4 * i)) =
      some (orderLoad ++ orderCheck ++ [orderJump]) := by decide +kernel

def orderAddress (s : State) := s.pc + 0x15a0#64

structure ScalarReads (s : State) : Prop where
  signature : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x21 + BitVec.ofNat 64 (32 + 8 * i.val)) 8 = true
  order : ∀ i : Fin 4, s.mem.canRead (orderAddress s + BitVec.ofNat 64 (8 * i.val)) 8 = true

def scalarWords (s : State) : Words :=
  ⟨s.readReg64 .x9, s.readReg64 .x10, s.readReg64 .x11, s.readReg64 .x12⟩

def orderWords (s : State) : Words :=
  ⟨s.readReg64 .x14, s.readReg64 .x15, s.readReg64 .x16, s.readReg64 .x17⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4500000 in
theorem loadedOrder (s : State) (grants : ScalarReads s) :
    let out := runDecoded orderLoad s
    scalarWords out = readWords s.mem (s.readReg64 .x21 + 32#64) ∧
    orderWords out = readWords s.mem (orderAddress s) ∧
    out.pc = s.pc + 20#64 ∧ out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status := by
  have a := grants.signature 0
  have b := grants.signature 1
  have c := grants.signature 2
  have d := grants.signature 3
  have e := grants.order 0
  have f := grants.order 1
  have g := grants.order 2
  have h := grants.order 3
  change s.mem.canRead (s.readReg64 .x21 + 32#64) 8 = true at a
  change s.mem.canRead (s.readReg64 .x21 + 40#64) 8 = true at b
  change s.mem.canRead (s.readReg64 .x21 + 48#64) 8 = true at c
  change s.mem.canRead (s.readReg64 .x21 + 56#64) 8 = true at d
  change s.mem.canRead (s.pc + 0x15a0#64 + 0#64) 8 = true at e
  change s.mem.canRead (s.pc + 0x15a0#64 + 8#64) 8 = true at f
  change s.mem.canRead (s.pc + 0x15a0#64 + 16#64) 8 = true at g
  change s.mem.canRead (s.pc + 0x15a0#64 + 24#64) 8 = true at h
  simp only [BitVec.add_zero, BitVec.add_assoc] at e f g h
  change s.mem.canRead (s.pc + 5536#64) 8 = true at e
  change s.mem.canRead (s.pc + 5544#64) 8 = true at f
  change s.mem.canRead (s.pc + 5552#64) 8 = true at g
  change s.mem.canRead (s.pc + 5560#64) 8 = true at h
  simp (config := {decide := true}) only [State.readReg64, State.readReg, RegFile.read, Bool.false_eq_true, if_false] at a b c d
  simp (config := {decide := true}) [orderLoad, ldp, scalarWords, orderWords, readWords, orderAddress,
    runDecoded, execInstWithSvc, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Memory.readSized, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
    State.advancePC, State.setPC, RegFile.read, RegFile.write, BitVec.add_assoc, a, b, c, d, e, f, g, h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem checkedOrder (s : State) :
    let out := runDecoded orderCheck s
    out.pstate.c = !((subLimbs (scalarWords s) (orderWords s)).2) ∧ out.pc = s.pc + 16#64 ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status := by
  have nonBorrow (a b : BitVec 64) (c : Bool) := (armSubWord a b c).2
  simp (config := {decide := true}) [orderCheck, scalarWords, orderWords, runDecoded,
    execInstWithSvc, execAddSubShift, execAddSubCarry, evalAddSub, State.readReg, State.readReg64,
    State.writeReg, subLimbs, nonBorrow, shiftVal, shift64, State.advancePC, State.setPState,
    BitVec.add_assoc]

theorem borrowOrder (a b : Words) : (subLimbs a b).2 = true ↔ a.value < b.value := by
  have relation := Crypto.Curve25519Sub.subLimbs_value a b
  have bound := (subLimbs a b).1.value_lt
  have limit := b.value_lt
  change (subLimbs a b).1.value < 2^256 at bound
  change b.value < 2^256 at limit
  cases bit : (subLimbs a b).2 <;> simp [bit, Crypto.Reference.Curve25519Sub.wordBound] at relation ⊢ <;> omega

def scalarGate (s : State) := execute orderJump (runDecoded orderCheck (runDecoded orderLoad s))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem scalarGate_effect (s : State) (reads : ScalarReads s)
    (literal : ofLE (fieldAt s (orderAddress s)) = ScalarAdd.order) :
    let out := scalarGate s
    out.pc = s.pc + (if ofLE (fieldAt s (s.readReg64 .x21 + 32#64)) < ScalarAdd.order
      then 40#64 else 304#64) ∧ out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status := by
  let a := runDecoded orderLoad s
  let b := runDecoded orderCheck a
  obtain ⟨ascalar, aorder, apc, amem, asp, astatus⟩ := loadedOrder s reads
  obtain ⟨flags, bpc, bmem, bsp, bstatus⟩ := checkedOrder a
  have carry : b.pstate.c =
      !(decide (ofLE (fieldAt s (s.readReg64 .x21 + 32#64)) < ScalarAdd.order)) := by
    rw [← literal]
    have nb : (subLimbs (scalarWords a) (orderWords a)).2 =
        decide (ofLE (fieldAt s (s.readReg64 .x21 + 32#64)) < ofLE (fieldAt s (orderAddress s))) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, ascalar, aorder, fieldAt, fieldAt, ofLE_words, ofLE_words]
      exact borrowOrder _ _
    exact flags.trans (congrArg Bool.not nb)
  have out : scalarGate s = if b.pstate.c then b.setPC (b.pc + 268#64) else b.advancePC := rfl
  change (scalarGate s).pc = _ ∧ (scalarGate s).mem = _ ∧ (scalarGate s).sp = _ ∧
    (scalarGate s).status = _
  rw [out, carry]
  have pc : b.pc = s.pc + 36#64 := by
    change b.pc = s.pc + 36#64
    change b.pc = a.pc + 16#64 at bpc
    change a.pc = s.pc + 20#64 at apc
    rw [bpc, apc, BitVec.add_assoc]
    bv_omega
  have memories : b.mem = s.mem := bmem.trans amem
  have stackEq : b.sp = s.sp := bsp.trans asp
  have statuses : b.status = s.status := bstatus.trans astatus
  by_cases small : ofLE (fieldAt s (s.readReg64 .x21 + 32#64)) < ScalarAdd.order
  · simp only [small, decide_true, Bool.not_true, Bool.false_eq_true, if_false, if_true,
      State.advancePC, State.setPC, pc, memories, stackEq, statuses, BitVec.add_assoc]
    exact ⟨by bv_omega, trivial, trivial, trivial⟩
  · simp only [small, decide_false, Bool.not_false, if_true, if_false,
      State.setPC, pc, memories, stackEq, statuses, BitVec.add_assoc]
    exact ⟨by bv_omega, trivial, trivial, trivial⟩

end Crypto.Ed25519.Verify.ARM64
