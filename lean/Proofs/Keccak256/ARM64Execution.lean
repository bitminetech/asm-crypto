import Proofs.Keccak256.ARM64RoundBody
import Proofs.Keccak256.InstructionBytes
import Proofs.ARM64.ImportedFetchTrace

namespace Crypto.Keccak256.ARM64

open Crypto.HMACSHA256 (Routine)
open Crypto.ARM64.Imported

def routine : Routine := ⟨0, (instructions.flatMap Array.toList).toArray⟩

def program (base : Address) : Arm64.Program := Crypto.HMACSHA256.ARM64.programAt routine base

set_option maxRecDepth 32768 in
set_option maxHeartbeats 60000000 in
theorem decoder_agrees :
    (decoded.map fun sites => sites.all fun site => decide
      (Crypto.HMACSHA256.ARM64.decodeAt routine site.1 = some site.2)).getD false = true := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem fetch_decoded {base : Address} {cpu : Arm64.State} {offset : Nat} {instruction : Arm64.Instr}
    (code : (program base).CodeLoaded cpu.mem) (atPC : cpu.pc = base + BitVec.ofNat 64 offset)
    (fits : offset < 2^64)
    (start : decodeAt offset = some instruction) :
    (program base).fetchMem cpu.mem cpu.pc = some instruction := by
  apply loaded_fetch_of_fetch code
  have relative : (cpu.pc - base).toNat = offset := by
    rw [atPC, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  unfold decodeAt instructionAt at start
  obtain ⟨sites, parsed, selected⟩ := Option.bind_eq_some_iff.mp start
  obtain ⟨site, member, matched⟩ := Option.bind_eq_some_iff.mp selected
  have atSite : site.1 = offset := by simpa using List.find?_some member
  have codeSite : site.2 = instruction := Option.some.inj matched
  have agrees := decoder_agrees
  rw [parsed] at agrees
  have correct := of_decide_eq_true (List.all_eq_true.mp agrees site (List.mem_of_find?_eq_some member))
  rw [atSite, codeSite] at correct
  have external : ((program base).externAt? cpu.pc).isSome = false := rfl
  simp only [Arm64.Program.fetch, external, Bool.false_eq_true, if_false]
  change ((program base).readWordOff (cpu.pc - base).toNat).bind Arm64.decode = _
  rw [relative]
  exact correct

/-- Retired instructions use the vendor's memory fetch and ISA transition.
The observed execution records all branches and data accesses of the path. -/
inductive Execution (base : Address) :
    Arm64.State → List Arm64.Instr → List InstructionObservation → Arm64.State → Prop where
  | nil (cpu : Arm64.State) (running : cpu.status = .Running) : Execution base cpu [] [] cpu
  | step {cpu out : Arm64.State} {instruction : Arm64.Instr} {rest : List Arm64.Instr}
      {observed : List InstructionObservation}
      (running : cpu.status = .Running)
      (fetched : (program base).fetchMem cpu.mem cpu.pc = some instruction)
      (tail : Execution base (Arm64.execInstWithSvc Arm64.noSyscalls instruction cpu) rest observed out) :
      Execution base cpu (instruction :: rest) (instructionObservation instruction cpu :: observed) out

theorem Execution.append {base : Address} {cpu mid out : Arm64.State} {one two : List Arm64.Instr}
    {before after : List InstructionObservation}
    (head : Execution base cpu one before mid) (tail : Execution base mid two after out) :
    Execution base cpu (one ++ two) (before ++ after) out := by
  induction head with
  | nil => exact tail
  | step running fetched _ ih => exact .step running fetched (ih tail)

end Crypto.Keccak256.ARM64
