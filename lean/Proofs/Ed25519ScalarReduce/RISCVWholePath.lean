import Proofs.Ed25519ScalarReduce.RISCVUpperGrants
import Proofs.Ed25519ScalarReduce.RISCVInterleaving
import Proofs.Ed25519ScalarReduce.RISCVPhaseGrants
import Proofs.Ed25519ScalarReduce.RISCVPrefixGrants

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 16000
set_option maxHeartbeats 5800000

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op observations run_core)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay checkFragment fragment_replay)
open Crypto.Poly1305.RISCV64 (execute execute_append dataEvents data_grants_of_events)

private def Fragment.offset : Fragment → Nat
  | .first => 0
  | .second => 100
  | .add => 114
  | .final => 126
  | .restore => 148

private theorem Fragment.linked_decode (fragment : Fragment) :
    checkFragment Text.entry.bytes fragment.offset (fragment.code.map Op.core) = true := by
  cases fragment <;> decide +kernel

private theorem multiplication_decode :
    checkFragment Text.multiply.bytes 0 (ScalarMul.RISCV64.program.map Op.core) = true := by
  decide +kernel

private theorem addition_decode :
    checkFragment Text.addition.bytes 0 Crypto.Ed25519.ScalarAdd.RISCV64.code = true := by
  decide +kernel

private theorem Replay.path {base : Addr} {s t : CPU} {trace : List (List Access)}
    (text : Text) (replay : Replay text.bytes (text.address base) s trace t) :
    Path base s trace t := by
  simpa only [List.append_nil] using Path.segment text replay (.nil t)

private theorem wrapper_path {base : Addr} {s : CPU} (placed : Placed base s) (fragment : Fragment)
    (pc : s.pc = base + BitVec.ofNat 64 fragment.offset)
    (grants : Crypto.AES128CTR.RISCV64.DataGrants (fragment.code.map Op.core) s) :
    Path base s (observations (fragment.code.map Op.core) s) (execute fragment.code s) := by
  have checked := fragment_replay fragment.linked_decode pc (placed.image .entry) (placed.grants .entry) grants
  have serial := Replay.path Text.entry checked
  rw [← run_core]
  exact serial

private theorem multiply_path {base : Addr} {s : CPU} (placed : Placed base s)
    (pc : s.pc = Text.multiply.address base)
    (grants : Crypto.Poly1305.RISCV64.DataGrants ScalarMul.RISCV64.program s) :
    Path base s (observations (ScalarMul.RISCV64.program.map Op.core) s)
      (execute ScalarMul.RISCV64.program s) := by
  have entry : s.pc = Text.multiply.address base + BitVec.ofNat 64 0 := by simpa using pc
  have checked := fragment_replay multiplication_decode entry (placed.image .multiply)
    (placed.grants .multiply) (core_grants grants)
  rw [← run_core]
  exact Replay.path .multiply checked

private theorem addition_path {base : Addr} {s : CPU} (placed : Placed base s)
    (pc : s.pc = Text.addition.address base)
    (grants : Crypto.AES128CTR.RISCV64.DataGrants Crypto.Ed25519.ScalarAdd.RISCV64.code s) :
    Path base s (observations Crypto.Ed25519.ScalarAdd.RISCV64.code s)
      (Crypto.P256.ModAdd.RISCV64.execute Crypto.Ed25519.ScalarAdd.RISCV64.code s) := by
  have entry : s.pc = Text.addition.address base + BitVec.ofNat 64 0 := by simpa using pc
  exact Replay.path .addition
    (fragment_replay addition_decode entry (placed.image .addition) (placed.grants .addition) grants)

theorem first_fragment_state_ambient (s : CPU) : execute Fragment.first.code s = lowerEntry s := by
  change execute ((setup ++ mulLowerArgs) ++ [CallSite.lowerProduct.op]) s = lowerEntry s
  rw [execute_append, execute_append, capture_and_copy]
  rfl

theorem upper_fragment (s : CPU) :
    execute Fragment.second.code (afterLower s) = upperEntry s := by
  change execute (mulUpperArgs ++ [CallSite.upperProduct.op]) (afterLower s) = _
  rw [execute_append]
  rfl

theorem sum_fragment (s : CPU) :
    execute Fragment.add.code (afterUpper s) = sumEntry s := by
  change execute (addArgs ++ [CallSite.sum.op]) (afterUpper s) = _
  rw [execute_append]
  rfl

theorem final_fragment (s : CPU) :
    execute Fragment.final.code (afterSum s) = finalEntry s := by
  change execute (finalArgs ++ [CallSite.standardProduct.op]) (afterSum s) = _
  rw [execute_append]
  rfl

private theorem no_data (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU)
    (none : dataEvents ops s = []) : Crypto.Poly1305.RISCV64.DataGrants ops s := by
  apply data_grants_of_events
  rw [none]
  simp

def wrapperTrace (fragment : Fragment) (s : CPU) := observations (fragment.code.map Op.core) s

def mulTrace (s : CPU) := observations (ScalarMul.RISCV64.program.map Op.core) s

def addTrace (s : CPU) := observations Crypto.Ed25519.ScalarAdd.RISCV64.code s

def trace (s : CPU) : List (List Access) :=
  wrapperTrace .first s ++ mulTrace (lowerEntry s) ++ wrapperTrace .second (afterLower s) ++
  mulTrace (upperEntry s) ++ wrapperTrace .add (afterUpper s) ++ addTrace (sumEntry s) ++
  wrapperTrace .final (afterSum s) ++ mulTrace (finalEntry s) ++ wrapperTrace .restore (afterFinal s)

theorem lower_execution (s : CPU) :
    execute ScalarMul.RISCV64.program (lowerEntry s) = afterLower s := rfl

theorem upper_execution (s : CPU) :
    execute ScalarMul.RISCV64.program (upperEntry s) = afterUpper s := rfl

theorem sum_execution (s : CPU) :
    Crypto.P256.ModAdd.RISCV64.execute Crypto.Ed25519.ScalarAdd.RISCV64.code (sumEntry s) = afterSum s := rfl

theorem final_execution (s : CPU) :
    execute ScalarMul.RISCV64.program (finalEntry s) = afterFinal s := rfl

attribute [local irreducible] lowerEntry upperEntry sumEntry finalEntry afterLower afterUpper afterSum afterFinal
  returned wrapperTrace mulTrace addTrace

theorem Invocation.serial_path {base : Addr} (call : Invocation base) :
    Path base call.cpu (trace call.cpu) (returned call.cpu) := by
  obtain ⟨_, low⟩ := call.lower_run
  obtain ⟨_, high⟩ := call.upper_run
  obtain ⟨_, final⟩ := call.final_run
  let s := call.cpu
  have initial := call.placed
  have atFirst : s.pc = base + BitVec.ofNat 64 Fragment.first.offset := by
    simpa [Fragment.offset] using call.entry
  have atSecond : (afterLower s).pc = base + BitVec.ofNat 64 Fragment.second.offset := low.cursor
  have atAdd : (afterUpper s).pc = base + BitVec.ofNat 64 Fragment.add.offset := high.cursor
  have atFinal : (afterSum s).pc = base + BitVec.ofNat 64 Fragment.final.offset := call.sum_run.cursor
  have atRestore : (afterFinal s).pc = base + BitVec.ofNat 64 Fragment.restore.offset := final.cursor
  have one := wrapper_path initial .first atFirst (core_grants call.first_fragment_grants)
  rw [first_fragment_state_ambient] at one
  have p1 := one.keeps_placed initial
  have two := multiply_path p1 call.lower_inputs.pc call.lower_grants
  rw [lower_execution] at two
  have p2 := two.keeps_placed p1
  have three := wrapper_path p2 .second atSecond (core_grants (no_data _ _ rfl))
  rw [upper_fragment] at three
  have p3 := three.keeps_placed p2
  have four := multiply_path p3 call.upper_inputs.pc call.upper_grants
  rw [upper_execution] at four
  have p4 := four.keeps_placed p3
  have five := wrapper_path p4 .add atAdd (core_grants (no_data _ _ rfl))
  rw [sum_fragment] at five
  have p5 := five.keeps_placed p4
  have six := addition_path p5 call.sum_inputs.pc call.sum_grants
  rw [sum_execution] at six
  have p6 := six.keeps_placed p5
  have seven := wrapper_path p6 .final atFinal (core_grants call.final_args_grants)
  rw [final_fragment] at seven
  have p7 := seven.keeps_placed p6
  have eight := multiply_path p7 call.final_inputs.pc call.final_grants
  rw [final_execution] at eight
  have p8 := eight.keeps_placed p7
  have nine := wrapper_path p8 .restore atRestore call.release_grants
  unfold trace wrapperTrace mulTrace addTrace returned
  exact (((((((one.append two).append three).append four).append five).append six).append seven).append eight).append nine

end Crypto.Ed25519.ScalarReduce.RISCV64
