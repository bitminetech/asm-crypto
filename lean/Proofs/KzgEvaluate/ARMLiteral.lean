import Proofs.KzgEvaluate.ARMSearch
import Proofs.KzgEvaluate.LiteralStore
namespace Crypto.Kzg.Evaluate.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)
open Crypto.P256.ModAdd.ARM64 (ReadBlock)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

open Crypto.P256.ModAdd.ARM64 (writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

def literalCode (b : Bool) := if b then reciprocal else exponent
def literalStart (b : Bool) := if b then site .factor + 4 else tickOut true
def literalNext (b : Bool) := startPC (if b then .finish else .power)
def wroteLiteral (b : Bool) (s : State) := runDecoded (literalCode b) s
def literalEvents (b : Bool) (s : State) := decodedEvents (literalCode b) s

open Crypto.P256.ModAdd.ARM64 (WriteBlock)

theorem literal_effect (s : State) (b : Bool) (aligned : s.spAligned = true)
    (w : WriteBlock s.mem (s.sp+32#64)) :
    let t := wroteLiteral b s
    t.mem = writeLimbs s.mem (s.sp+32#64) (literalWords b) ∧ t.pc = s.pc + 12#64 ∧
    t.status = s.status ∧ t.sp = s.sp ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧ t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧ t.readReg64 .x24 = s.readReg64 .x24 := by
  obtain ⟨a,c,d,e⟩ := w
  simp only [State.spAligned,beq_iff_eq] at aligned
  simp (config := {decide := true}) [BitVec.add_assoc] at a c d e
  cases b <;> simp (config := {decide := true}) [wroteLiteral,literalCode,literalWords,writeLimbs,wordAt,
    exponent_bytes,reciprocal_bytes,exponentOps,reciprocalOps,runDecoded,execInstWithSvc,execAddSubImm,
    evalAddSub,execMoveWide,execStp,State.spAligned,checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,evalAddrMode,
    Memory.writeSized,State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.setPC,State.setMem,
    State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc,addWithCarry64_add,writeWords,a,c,d,e,aligned]

end Crypto.Kzg.Evaluate.ARM64
