import Proofs.Keccak256.X86RoundBody
import Proofs.Keccak256.InstructionBytes
import Proofs.HMACSHA256.X86Program

namespace Crypto.Keccak256.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.HMACSHA256.X86_64 (localAccesses PermittedAccesses)

def loaded (base : Val) (cpu : Cpu) : Prop :=
  CodeLoaded (fun address => UInt8.ofBitVec (cpu.mem.read address)) base instructions

/-- Boundary metadata determines how many bytes to fetch. The operation is
decoded from the current memory, including for each retired REP step. -/
def fetch (base : Val) (cpu : Cpu) : Option Instr := do
  let expected ← decodeAt (cpu.rip - base).toNat
  decodeChunk (fetchBytes (fun address => UInt8.ofBitVec (cpu.mem.read address)) cpu.rip expected.len)

set_option maxRecDepth 8192 in
theorem fetch_loaded {base : Val} {cpu : Cpu} {offset : Nat} {instruction : Instr}
    (code : loaded base cpu) (address : cpu.rip = base + BitVec.ofNat 64 offset)
    (fits : offset < 2^64) (decodedAt : decodeAt offset = some instruction) :
    fetch base cpu = some instruction := by
  have relative : (cpu.rip - base).toNat = offset := by
    rw [address, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  unfold fetch
  rw [relative]
  change (decodeAt offset).bind (fun expected => decodeChunk
    (fetchBytes (fun address => UInt8.ofBitVec (cpu.mem.read address)) cpu.rip expected.len)) = _
  rw [decodedAt, Option.bind_some, address]
  unfold decodeAt instructionAt at decodedAt
  obtain ⟨sites, parsed, picked⟩ := Option.bind_eq_some_iff.mp decodedAt
  obtain ⟨site, found, result⟩ := Option.bind_eq_some_iff.mp picked
  have member := List.mem_of_find?_eq_some found
  have offsetAt : site.1 = offset := by simpa using List.find?_some found
  have inst : site.2 = instruction := Option.some.inj result
  have inCode : (offset, instruction) ∈ sites := by
    convert member using 1
    exact (Prod.ext offsetAt inst).symm
  obtain ⟨siteBytes⟩ := decodedBytes parsed inCode
  exact siteBytes.fetch_code code

/-- Each recorded step includes the authority checks for instruction fetch
and all bytes of the modeled data operands. -/
inductive Execution (base : Val) (authority : Authority) :
    Cpu → List Instr → List Crypto.X86_64.Event → Cpu → Prop where
  | nil (cpu : Cpu) : Execution base authority cpu [] [] cpu
  | step {cpu out : Cpu} {instruction : Instr} {rest : List Instr}
      {accesses : List DataAccess} {events : List Crypto.X86_64.Event}
      (live : cpu.ms = none) (fetched : fetch base cpu = some instruction)
      (observed : localAccesses cpu instruction = some accesses)
      (permitted : PermittedAccesses authority cpu instruction accesses)
      (tail : Execution base authority (X86.step instruction cpu) rest events out) :
      Execution base authority cpu (instruction :: rest) ((cpu.rip, instruction, accesses) :: events) out

theorem Execution.append {base : Val} {authority : Authority} {cpu mid out : Cpu} {one two : List Instr}
    {before after : List Crypto.X86_64.Event}
    (head : Execution base authority cpu one before mid)
    (tail : Execution base authority mid two after out) :
    Execution base authority cpu (one ++ two) (before ++ after) out := by
  induction head with
  | nil => exact tail
  | step live fetched observed permitted _ ih => exact .step live fetched observed permitted (ih tail)

theorem Execution.run_code {base : Val} {authority : Authority} {cpu out : Cpu}
    {code : List Instr} {events : List Crypto.X86_64.Event} (path : Execution base authority cpu code events out) :
    runRoundCode code cpu = out := by
  induction path with
  | nil => rfl
  | step _ _ _ _ _ ih => exact ih

end Crypto.Keccak256.X86_64
