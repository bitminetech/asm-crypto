import Proofs.BlsG1Uncompress.X86ADXParserFamily

set_option maxRecDepth 25000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86
open Crypto.Keccak256 (decodeSequence instructionAt byteLength)
open Crypto.X86_64.FieldReplay (decodeAt fetch)

abbrev x86Tape (bytes : List (Array UInt8)) :=
  decodeSequence decodeChunk Instr.len (byteLength bytes) 0 bytes

def standardTape : List (Nat × Instr) := (x86Tape x86Instructions).getD []

def firstCommonTape := standardTape.take 100
def middleCommonTape := (standardTape.drop 101).take 55
def lastCommonTape := standardTape.drop 157

def parseInstruction (fast : Bool) : Instr :=
  if fast then ⟨.call (.rel (BitVec.ofInt 64 (Crypto.BlsG1Uncompress.ADX.x86FromBytesDelta - 0x18a - 5))), 5⟩
  else CallSite.parse.call

def negateInstruction (fast : Bool) : Instr :=
  if fast then ⟨.call (.rel (BitVec.ofInt 64 (Crypto.BlsG1Uncompress.ADX.x86NegDelta - 0x290 - 5))), 5⟩
  else CallSite.negate.call

def profileTape (fast : Bool) : List (Nat × Instr) :=
  firstCommonTape ++ [(0x18a, parseInstruction fast)] ++ middleCommonTape ++
    [(0x290, negateInstruction fast)] ++ lastCommonTape

theorem standard_tape : x86Tape x86Instructions = some (profileTape false) := by decide +kernel

theorem adx_tape : x86Tape Crypto.BlsG1Uncompress.ADX.x86Instructions = some (profileTape true) := by decide +kernel

theorem wrapper_common_decode (off : Nat) (beforeParse : off ≠ 0x18a) (beforeNegate : off ≠ 0x290) :
    decodeAt decodeChunk x86Instructions off =
    decodeAt decodeChunk Crypto.BlsG1Uncompress.ADX.x86Instructions off := by
  change Crypto.Keccak256.instructionAt (x86Tape x86Instructions) off =
    Crypto.Keccak256.instructionAt (x86Tape Crypto.BlsG1Uncompress.ADX.x86Instructions) off
  rw [standard_tape, adx_tape]
  change ((profileTape false).find? (fun item => item.1 == off)).bind (fun entry => some entry.2) =
    ((profileTape true).find? (fun item => item.1 == off)).bind (fun entry => some entry.2)
  simp only [profileTape, List.find?_append,
    List.find?_cons, BEq.beq, decide_eq_false beforeParse.symm, decide_eq_false beforeNegate.symm,
    Bool.false_eq_true, if_false, List.find?_nil, Option.or_none]

theorem wrapper_common_fetch {base : Val} (s : Cpu)
    (beforeParse : (s.rip - base).toNat ≠ 0x18a)
    (beforeNegate : (s.rip - base).toNat ≠ 0x290) :
    fetch decodeChunk x86Instructions base s =
      fetch decodeChunk Crypto.BlsG1Uncompress.ADX.x86Instructions base s := by
  change (decodeAt decodeChunk x86Instructions (s.rip - base).toNat).bind _ =
    (decodeAt decodeChunk Crypto.BlsG1Uncompress.ADX.x86Instructions (s.rip - base).toNat).bind _
  rw [wrapper_common_decode _ beforeParse beforeNegate]

end Crypto.BlsG1Uncompress.X86_64
