import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntrancePair

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

open Crypto.ARM64.Linked (LinkedExecution)


open Dispatch (Placement)


open Records (Context Events)


def pointer (dst src : Reg) : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset src 8),.addSubShift .W64 .ADD dst src .x9 .LSL 0]
def payload := pointer .x20 .x1 ++ pointer .x21 .x2 ++ pointer .x22 .x3 ++
  [.addSubImm .W64 .ADD .x23 .x23 8 false]

def strides : List Instr := [
  .addSubImm .W64 .ADD .x9 .x23 130 true,.moveWide .W64 .MOVZ .x10 144 0,
  .dataProc3 .W64 .MADD .x10 .x10 .x25 .xzr,.bitfield .W64 .UBFM .x11 .x25 59 58]
def store (d : BitVec 64) : Instr := .str .X64 .x9 (.Offset .sp d)
def advance (r : Reg) : Instr := .addSubShift .W64 .ADD .x9 .x9 r .LSL 0
def slots := [store 0,advance .x10,store 8,advance .x10,store 16,advance .x11,store 24,
  advance .x11,store 32,advance .x11,store 40,advance .x11,store 48,advance .x10,store 56]
def finish : List Instr := [.moveWide .W64 .MOVZ .x12 160 0,.dataProc3 .W64 .MADD .x9 .x12 .x25 .x9,
  .addSubImm .W64 .ADD .x9 .x9 88 false,store 64,.moveWide .W64 .MOVZ .x26 0 0]

def start := 92
def ops := payload ++ strides ++ slots ++ finish

def checked (p : Placement) :=
  checkStraightLine (Calls.program p) start ops

theorem linked {p : Placement} (profile : p ∈ arm64ShaCalls) :
    checked p = true := by
  have all : arm64ShaCalls.all checked = true := by
    decide +kernel
  exact List.all_eq_true.mp all p profile

#print axioms linked
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
