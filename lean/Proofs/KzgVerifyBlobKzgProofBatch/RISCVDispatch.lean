import Proofs.KzgVerifyBlobKzgProofBatch.Dispatch
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVReplay

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 46000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calls
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk runDecoded)
open Crypto.Poly1305.RISCV64 (CodeGrants executableAt)
open Crypto.Keccak256 (CodeLoaded byteLength fetchBytes decodeSequence instructionAt decodedBytes)
open Crypto.ARM64.Imported (address_delta)

def bytes (p : Placement) := riscvInstructions.set riscvShaIndex p.2.2
def call (p : Placement) (c : Call) : Op :=
  .core (.core (.core (.jal 1 (BitVec.ofInt 64 (delta p c - c.1)))))

def locate (p : Placement) :=
  instructionAt (decodeSequence decodeChunk Op.width (byteLength (bytes p)) 0 (bytes p))

def site (p : Placement) (c : Call) :=
  decide (locate p c.1 = some (call p c) ∧ c.1 % 2 = 0 ∧ c.1 + 4 ≤ byteLength (bytes p))

theorem all_sites : checked riscvShaCalls riscvCalls site = true := by decide +kernel

def entered (p : Placement) (c : Call) (base : Addr) (s : CPU) :=
  {s.put 1#5 (link 4 c base) with pc := target p c base}

theorem call_effect {base : Addr} (p : Placement) (c : Call) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 c.1) :
    runDecoded [call p c] s = entered p c base s := by
  change {s.put 1#5 (s.pc + 4#64) with pc := s.pc + BitVec.ofInt 64 (delta p c - c.1)} = _
  rw [pc,destination,BitVec.add_assoc,← BitVec.ofNat_add]
  rfl

def readCode (s : CPU) (a : Addr) := UInt8.ofBitVec (s.mem.read8 a)
def fetchAt (p : Placement) (base : Addr) (s : CPU) : Option Op := do
  let op ← locate p (s.pc - base).toNat
  decodeChunk (fetchBytes (readCode s) s.pc op.width)

theorem call_replay {base : Addr} {p : Placement} {c : Call} (s : CPU)
    (placed : p ∈ riscvShaCalls) (member : c ∈ riscvCalls)
    (pc : s.pc = base + BitVec.ofNat 64 c.1)
    (code : CodeLoaded (readCode s) base (bytes p)) (entry : CodeGrants (bytes p) base s) :
    fetchAt p base s = some (call p c) ∧
    ((call p c).accesses s).all (Access.permitted s.mem) = true ∧
    (call p c).accesses s = [.fetch s.pc 4] ∧ (call p c).step s = entered p c base s := by
  obtain ⟨fit,ok⟩ := extract all_sites placed member
  unfold site at ok
  obtain ⟨dec,even,range⟩ := of_decide_eq_true ok
  refine ⟨?_,?_,rfl,call_effect p c s pc⟩
  · have rel : (s.pc - base).toNat = c.1 := by
      rw [pc,address_delta,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
    change (locate p (s.pc - base).toNat).bind
      (fun op => decodeChunk (fetchBytes (readCode s) s.pc op.width)) = _
    rw [rel,dec,Option.bind_some,pc]
    unfold locate instructionAt at dec
    obtain ⟨sites,scanned,found⟩ := Option.bind_eq_some_iff.mp dec
    obtain ⟨pair,selected,exactOp⟩ := Option.bind_eq_some_iff.mp found
    have eq : pair = (c.1,call p c) := Prod.ext (by simpa using List.find?_some selected)
      (Option.some.inj exactOp)
    have present := List.mem_of_find?_eq_some selected
    rw [eq] at present
    obtain ⟨decoded⟩ := decodedBytes scanned present
    exact decoded.fetch_code code
  · change [Access.fetch s.pc 4].all (Access.permitted s.mem) = true
    simp only [List.all_cons,List.all_nil,Bool.and_true]
    exact executableAt entry c.1 4 pc even range

#print axioms all_sites
#print axioms call_effect
#print axioms call_replay
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calls
