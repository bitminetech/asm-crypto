import Proofs.BlsG2Uncompress.X86Publish

set_option maxRecDepth 25000
set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}


open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (Family)
open Crypto.BlsG1Uncompress.X86_64 (StandardParserEntry ADXParserEntry)
open Crypto.BlsFpNeg (FieldElement modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsG1Uncompress.X86_64 (parserAuthority parser_authority_scoped)

variable {high : Bool} {u v : Cpu} {ev : List Event}


open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
variable {site : CallSite} {off : Nat} {x : Element} {m n : Cpu}

open Crypto.BlsFpNeg (modulus)
open Crypto.Keccak256 (byteLength)
variable {args trail : List Event} {y : Nat × Nat}

open Crypto.X86_64 (DataByte)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords slice_valid slice_inside slices_disjoint)
open Crypto.BlsG2Double (pointRegion readPoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open EthLib.Base.ByteOrder (toLE)
variable {z : Element}

open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Uncompress.X86_64 (copy_region_grants wrapper_replay_image)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)
variable {wa wb : Authority}

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsG1Neg.X86_64 (observations observations_append replay_observes)

theorem requested_bit (a : Cpu) (head : a.regs.get .r12 = (headerByte a).zeroExtend 64) :
    ((a.regs.get .r12 >>> (5 : Nat)) &&& 1#64) = signWord (inputBytes a)[0] := by
  rw [head, headerByte]
  have bit (b : BitVec 8) :
      (b.zeroExtend 64 >>> (5 : Nat)) &&& 1#64 = if b &&& 32#8 = 0#8 then 0#64 else 1#64 := by
    have all : ∀ i : Fin 256, let x : BitVec 8 := ⟨i⟩;
        (x.zeroExtend 64 >>> (5 : Nat)) &&& 1#64 = if x &&& 32#8 = 0#8 then 0#64 else 1#64 := by decide +kernel
    exact all b.toFin
  rw [bit]
  by_cases clear : (inputBytes a)[0] &&& 0x20 = 0
  · have h := congrArg UInt8.toBitVec clear
    simp [UInt8.toBitVec_and] at h
    change (inputBytes a)[0].toBitVec &&& 32#8 = 0#8 at h
    simp [signWord, clear, h]
  · have h : (inputBytes a)[0].toBitVec &&& 32#8 ≠ 0#8 := by
      intro eq
      apply clear
      apply UInt8.toBitVec_inj.mp
      simpa only [UInt8.toBitVec_and] using eq
    simp [signWord, clear, h]

def signTest := signPrepare ++ [signCompare, signBranch]

def signEvents (pc sp : Val) : List Event :=
  [(pc, signMove, []), (pc + 3#64, signShift, []), (pc + 7#64, signMask, []),
    (pc + 10#64, signCompare, [⟨false, sp + 384#64, 8⟩]), (pc + 18#64, signBranch, [])]

set_option maxHeartbeats 2400000 in
theorem sign_events (s : Cpu) (live : s.ms = none) :
    observations signTest s = signEvents s.rip (s.regs.get .rsp) := by
  have before := prepare_sign s live
  have tail (t : Cpu) (active : t.ms = none) :
      observations [signCompare, signBranch] t =
        [(t.rip, signCompare, [⟨false, t.regs.get .rsp + 384#64, 8⟩]),
          (t.rip + 8#64, signBranch, [])] := by
    simp [signCompare, signBranch, observations, Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, active,
      Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.setFlags, Cpu.setRip, fromReg, Ea.addr, Ea.offset]
  rw [signTest, observations_append, tail _ before.live, before.stack, before.pc]
  simp [signEvents, signPrepare, signMove, signShift, signMask, observations, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, live,
    Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Flags.shiftCount, BitVec.add_assoc]

def ReadSign (wa : Authority) (s : Cpu) :=
  ∀ p, DataByte ⟨false, s.regs.get .rsp + 384#64, 8⟩ p → X86.canonical p = true ∧ wa.readable p

theorem sign_grants (s : Cpu) (live : s.ms = none) (read : ReadSign wa s) :
    DataGrants wa signTest s := by
  apply grants_from_events
  · intro event seen access hit p byte
    rw [sign_events s live, signEvents] at seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl | rfl <;> simp only [List.not_mem_nil, List.mem_singleton] at hit
    subst access
    exact read p byte
  · exact checked_supported (sign_checked false)

theorem sign_test_input (s : Cpu) (live : s.ms = none) :
    (execute signPrepare s).regs.get .rbx = s.regs.get .rbx := by
  let moved := step signMove s
  have moveDone := step_mov_reg_reg (s := s) (len := 3) .d .rax .r12 live
  have movedLive : moved.ms = none := (congrArg Cpu.ms moveDone).trans live
  have movedRegs := congrArg Cpu.regs moveDone
  change moved.regs = s.regs.set .rax (Value.writeView .d (s.regs.get .rax) (s.getReg .d .r12)) at movedRegs
  let shifted := step signShift moved
  have shiftRegs : shifted.regs = moved.regs.set .rax (moved.regs.get .rax >>> (5 : Nat)) := by
    simp (config := {decide := true}) [shifted, signShift, step, Cpu.stopped, movedLive, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView_q, Value.trunc_q, Flags.shiftCount]
  have shiftLive : shifted.ms = none := by
    simp (config := {decide := true}) [shifted, signShift, step, Cpu.stopped, movedLive, Cpu.readOperand,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Flags.shiftCount]
  have maskDone := step_and_reg_op (s := shifted) (len := 3) .d .rax false (.imm 1) shiftLive rfl
  change (step signMask shifted).regs.get .rbx = _
  rw [show signMask = ⟨.bin .and .d (.reg .rax) (.imm 1), 3⟩ from rfl, maskDone]
  simp (config := {decide := true}) [Regs.get_set_ne, shiftRegs, movedRegs]

#print axioms requested_bit
#print axioms sign_events
#print axioms sign_grants
#print axioms sign_test_input

end Crypto.BlsG2Uncompress.X86_64
