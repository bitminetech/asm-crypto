import Proofs.BlsFinalExponentiation.Arguments
import Proofs.BlsFinalExponentiation.ARMFragments

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)

open Crypto.Poly1305.ARM64 (addImm call_state)

def stateArgs (site : Site) (s : Arm64.State) := runDecoded (arguments site) s

theorem encoded_offset (a : Argument) :
    (BitVec.ofNat 12 a.offset).zeroExtend 64 = BitVec.ofNat 64 a.offset := by
  cases a <;> rename_i i <;> cases i <;> decide +kernel

structure Prepared (site : Site) (s t : Arm64.State) : Prop where
  src : t.readReg64 .x0 = s.readReg64 (baseReg site.arg0) + BitVec.ofNat 64 site.arg0.offset
  middle : t.readReg64 .x1 = s.readReg64 (baseReg site.arg1) +
    BitVec.ofNat 64 site.arg1.offset
  last : ∀ b, site.arg2 = some b →
    t.readReg64 .x2 = s.readReg64 (baseReg b) + BitVec.ofNat 64 b.offset
  dst : t.readReg64 .x19 = s.readReg64 .x19
  left : t.readReg64 .x20 = s.readReg64 .x20
  work : t.readReg64 .x21 = s.readReg64 .x21
  table : t.readReg64 .x22 = s.readReg64 .x22
  stack : t.sp = s.sp
  mem : t.mem = s.mem
  live : t.status = s.status
  pc : t.pc = s.pc + BitVec.ofNat 64 (4 * (arguments site).length)

open Crypto.ChaCha20.ARM64 (execute)

private def put (s : Arm64.State) (r : Arm64.Reg) (v : Word) := (s.writeReg64 r v).advancePC

private theorem run_address (s : Arm64.State) (r : Fin 3) (a : Argument) :
    execute (addImm (.gpr (BitVec.ofNat 5 r.val)) (baseReg a) a.offset) s =
      put s (.gpr (BitVec.ofNat 5 r.val)) (s.readReg64 (baseReg a) + BitVec.ofNat 64 a.offset) := by
  have width := encoded_offset a
  change execute (.addSubImm .W64 .ADD (.gpr (BitVec.ofNat 5 r.val)) (baseReg a)
    (BitVec.ofNat 12 a.offset) false) s = _
  rcases a with (⟨⟩ | ⟨⟩) <;> fin_cases r <;>
    simp (config := {decide := true}) [execute, Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, addWithCarry64_add, baseReg, put] at width ⊢ <;>
    simp_all [Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg]

private theorem reg_put_other (s : Arm64.State) (r q : BitVec 5) (v : Word) (away : q ≠ r) :
    (put s (.gpr r) v).readReg64 (.gpr q) = s.readReg64 (.gpr q) := by
  by_cases special : r = 31#5
  · simp [put, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.advancePC,
      Arm64.RegFile.write, Arm64.RegFile.read, special]
  · simp [put, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.advancePC,
      Arm64.RegFile.write, Arm64.RegFile.read, special, away]

private theorem reg_put_same (s : Arm64.State) (r : BitVec 5) (v : Word) (ordinary : r ≠ 31#5) :
    (put s (.gpr r) v).readReg64 (.gpr r) = v := by
  simp [put, Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.advancePC,
    Arm64.RegFile.write, Arm64.RegFile.read, ordinary]

private theorem base_put (s : Arm64.State) (r : Fin 3) (a : Argument) (v : Word) :
    (put s (.gpr (BitVec.ofNat 5 r.val)) v).readReg64 (baseReg a) = s.readReg64 (baseReg a) := by
  cases a <;> rename_i i <;> cases i <;> fin_cases r <;> exact reg_put_other _ _ _ _ (by decide)

private theorem base_put_zero (s : Arm64.State) (a : Argument) (v : Word) :
    (put s (.gpr 0#5) v).readReg64 (baseReg a) = s.readReg64 (baseReg a) := base_put s 0 a v

private theorem base_put_one (s : Arm64.State) (a : Argument) (v : Word) :
    (put s (.gpr 1#5) v).readReg64 (baseReg a) = s.readReg64 (baseReg a) := base_put s 1 a v

private theorem binary_effect {site : Site} {a b : Argument} (head : site.arg1 = a)
    (tail : site.arg2 = some b)
    (shape : arguments site = [addImm .x0 (baseReg site.arg0) site.arg0.offset,
      addImm .x1 (baseReg a) a.offset, addImm .x2 (baseReg b) b.offset]) (s : Arm64.State) :
    Prepared site s (stateArgs site s) := by
  unfold stateArgs
  rw [shape]
  change Prepared site s (execute (addImm .x2 (baseReg b) b.offset)
    (execute (addImm .x1 (baseReg a) a.offset) (execute (addImm .x0 (baseReg site.arg0) site.arg0.offset) s)))
  rw [show addImm .x0 (baseReg site.arg0) site.arg0.offset = addImm (.gpr (BitVec.ofNat 5 (0 : Fin 3).val)) (baseReg site.arg0) site.arg0.offset from rfl, run_address, show addImm .x1 (baseReg a) a.offset = addImm (.gpr (BitVec.ofNat 5 (1 : Fin 3).val)) (baseReg a) a.offset from rfl,
    run_address, show addImm .x2 (baseReg b) b.offset = addImm (.gpr (BitVec.ofNat 5 (2 : Fin 3).val)) (baseReg b) b.offset from rfl,
    run_address]
  simp only [show BitVec.ofNat 5 (0 : Fin 3).val = 0#5 from rfl,
    show BitVec.ofNat 5 (1 : Fin 3).val = 1#5 from rfl,
    show BitVec.ofNat 5 (2 : Fin 3).val = 2#5 from rfl,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · rw [reg_put_other _ _ _ _ (by decide), reg_put_other _ _ _ _ (by decide), reg_put_same _ _ _ (by decide)]
  · rw [reg_put_other _ _ _ _ (by decide), reg_put_same _ _ _ (by decide), base_put_zero, head]
  · intro x h
    rw [tail] at h
    obtain rfl := Option.some.inj h
    rw [reg_put_same _ _ _ (by decide), base_put_one, base_put_zero]
  · rw [reg_put_other _ _ _ _ (by decide), reg_put_other _ _ _ _ (by decide), reg_put_other _ _ _ _ (by decide)]
  · rw [reg_put_other _ _ _ _ (by decide), reg_put_other _ _ _ _ (by decide), reg_put_other _ _ _ _ (by decide)]
  · rw [reg_put_other _ _ _ _ (by decide), reg_put_other _ _ _ _ (by decide), reg_put_other _ _ _ _ (by decide)]
  · rw [reg_put_other _ _ _ _ (by decide), reg_put_other _ _ _ _ (by decide), reg_put_other _ _ _ _ (by decide)]
  · rw [shape]
    change s.pc + 4#64 + 4#64 + 4#64 = s.pc + 12#64
    simp [BitVec.add_assoc]

private theorem unary_effect (site : Site) (none : site.arg2 = none) (s : Arm64.State) :
    Prepared site s (stateArgs site s) := by
  have shape : arguments site = [addImm .x0 (baseReg site.arg0) site.arg0.offset,
      addImm .x1 (baseReg site.arg1) site.arg1.offset] := by
    simp [arguments, Site.args, none]
  unfold stateArgs
  rw [shape]
  let a := site.arg1
  change Prepared site s (execute (addImm .x1 (baseReg a) a.offset)
    (execute (addImm .x0 (baseReg site.arg0) site.arg0.offset) s))
  rw [show addImm .x0 (baseReg site.arg0) site.arg0.offset = addImm (.gpr (BitVec.ofNat 5 (0 : Fin 3).val)) (baseReg site.arg0) site.arg0.offset from rfl, run_address, show addImm .x1 (baseReg a) a.offset = addImm (.gpr (BitVec.ofNat 5 (1 : Fin 3).val)) (baseReg a) a.offset from rfl,
    run_address]
  simp only [show BitVec.ofNat 5 (0 : Fin 3).val = 0#5 from rfl,
    show BitVec.ofNat 5 (1 : Fin 3).val = 1#5 from rfl,
    show BitVec.ofNat 5 (2 : Fin 3).val = 2#5 from rfl,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · rw [reg_put_other _ _ _ _ (by decide), reg_put_same _ _ _ (by decide)]
  · rw [reg_put_same _ _ _ (by decide), base_put_zero]
  · intro _ no
    rw [none] at no
    cases no
  · rw [reg_put_other _ _ _ _ (by decide), reg_put_other _ _ _ _ (by decide)]
  · rw [reg_put_other _ _ _ _ (by decide), reg_put_other _ _ _ _ (by decide)]
  · rw [reg_put_other _ _ _ _ (by decide), reg_put_other _ _ _ _ (by decide)]
  · rw [reg_put_other _ _ _ _ (by decide), reg_put_other _ _ _ _ (by decide)]
  · rw [shape]
    change s.pc + 4#64 + 4#64 = s.pc + 8#64
    simp [BitVec.add_assoc]

theorem arguments_effect (site : Site) (s : Arm64.State) : Prepared site s (stateArgs site s) := by
  cases selected : site.arg2 with
  | none => exact unary_effect site selected s
  | some b =>
    apply binary_effect rfl selected _ s
    simp [arguments, Site.args, selected]

end Crypto.BlsFinalExponentiation.ARM64
