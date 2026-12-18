import Proofs.BlsXmd.ARMStack
import Proofs.BlsXmd.ARMCopyTrace

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg State Instr Memory)
open Crypto.ARM64.Imported

open Crypto.HMACSHA256.ARM64 (programAt saveCode restoreCode)
open Crypto.Poly1305.ARM64 (checkStraightLine)

def move (d s : Reg) : Instr := .logicalShift .W64 .ORR d .xzr s .LSL 0
def plus (d s : Reg) (n : BitVec 12) : Instr := .addSubImm .W64 .ADD d s n false
def sumReg (d a b : Reg) : Instr := .addSubShift .W64 .ADD d a b .LSL 0
def constant (d : Reg) (n : BitVec 16) : Instr := .moveWide .W64 .MOVZ d n 0
def read64 (d a : Reg) (n : Address) : Instr := .ldr .W64 .X64 false d (.Offset a n)
def store64 (s a : Reg) (n : Address) : Instr := .str .X64 s (.Offset a n)
def cmpReg (a b : Reg) : Instr := .addSubShift .W64 .SUBS .xzr a b .LSL 0

def arguments : List Instr := [
  move .x19 .x0,move .x20 .x1,read64 .x21 .x2 0,plus .x22 .x3 8,plus .x23 .x4 24,
  constant .x9 24,.stp .W64 .x9 .x21 (.Offset .x4 8)]

def testTag : List Instr := [
  .ldp .W64 false .x24 .x25 (.Offset .x20 8),sumReg .x24 .x20 .x24,plus .x26 .x22 360,
  .addSubImm .W64 .SUBS .xzr .x25 255 false,.bCond .LS 92]

def longTag : List Instr := [
  .adr false .x9 39348,.ldp .W64 false .x10 .x11 (.Offset .x9 0),
  .stp .W64 .x10 .x11 (.Offset .x26 0),.ldr .W32 .B8 false .x10 (.Offset .x9 16),
  .str .B8 .x10 (.Offset .x26 16),plus .x10 .x26 17,move .x12 .x25]

def hashedTag : List Instr := [constant .x25 32,.b 32]
def shortTag : List Instr := [plus .x10 .x22 64,move .x12 .x25]

def sealTag : List Instr := [
  plus .x9 .x22 64,.str .B8 .x25 (.RegOffset .x9 .x25 .UXTX 0),
  plus .x25 .x25 1,store64 .x25 .x22 328]

def zeroPair : Instr := .stp .W64 .xzr .xzr (.PostIndex .x12 16)
def zeroPad : List Instr := [plus .x12 .x26 0,zeroPair,zeroPair,zeroPair,zeroPair]
def loadMessage : List Instr := [plus .x10 .x26 64,
  .ldp .W64 false .x11 .x12 (.Offset .x19 8),sumReg .x11 .x19 .x11]

def put (r : Reg) : Instr := .str .B8 r (.PostIndex .x10 1)
def suffix : List Instr := [plus .x11 .x22 64,read64 .x12 .x22 328]
def putLength : List Instr := [.bitfield .W32 .UBFM .x9 .x21 8 31,
  put .x9,put .x21,put .xzr] ++ suffix

inductive HashSite where
  | dst | seed | block
  deriving DecidableEq

def HashSite.atPC : HashSite → Nat
  | .dst => 152
  | .seed => 332
  | .block => 432

def HashSite.result : HashSite → BitVec 12
  | .dst => 64
  | .seed => 0
  | .block => 32

def HashSite.measure : HashSite → Instr
  | .dst => plus .x13 .x25 17
  | _ => .addSubShift .W64 .SUB .x13 .x10 .x26 .LSL 0

def HashSite.setup (site : HashSite) : List Instr := [site.measure,plus .x0 .x22 336,
  constant .x10 24,plus .x11 .x13 24,.stp .W64 .x11 .x10 (.Offset .x0 0),
  store64 .x13 .x0 16,plus .x1 .x22 site.result]

def HashSite.call (site : HashSite) (image : Image) : Instr :=
  .bl (BitVec.ofInt 64 (image.artifact.shaDelta - (site.atPC : Int)))

def seedPair : List Instr := [
  .ldp .W64 false .x9 .x10 (.PostIndex .x11 16),.stp .W64 .x9 .x10 (.PostIndex .x12 16)]
def firstBlock : List Instr := [plus .x11 .x22 0,plus .x12 .x22 360] ++
  seedPair ++ seedPair ++ [constant .x27 1,constant .x28 0]
def putIndex : List Instr := [plus .x10 .x26 32,put .x27] ++ suffix
def clip : List Instr := [.addSubShift .W64 .SUB .x12 .x21 .x28 .LSL 0,
  constant .x9 32,cmpReg .x12 .x9,.condSelect .W64 .CSEL .x12 .x12 .x9 .CC,
  sumReg .x10 .x23 .x28,plus .x11 .x22 32,sumReg .x28 .x28 .x12]

def done : List Instr := [cmpReg .x28 .x21,.bCond .CS 76]
def xorAt (off : Address) : List Instr := [read64 .x9 .x22 off,read64 .x10 .x22 (off+32),
  .logicalShift .W64 .EOR .x9 .x9 .x10 .LSL 0,store64 .x9 .x26 off]
def nextBlock : List Instr := [plus .x27 .x27 1] ++ xorAt 0 ++ xorAt 8 ++ xorAt 16 ++ xorAt 24 ++
  [.b (-192#64)]

def fragmentAt (image : Image) := checkStraightLine (programAt (routine image))

theorem entry_exact (image : Image) :
    fragmentAt image 0 (saveCode 96) = true ∧
    fragmentAt image 28 arguments = true ∧
    fragmentAt image 56 testTag = true := by
  cases image <;> decide +kernel

theorem tag_exact (image : Image) :
    fragmentAt image 76 longTag = true ∧
    fragmentAt image 156 hashedTag = true ∧
    fragmentAt image 164 shortTag = true ∧
    fragmentAt image 192 sealTag = true := by
  cases image <;> decide +kernel

theorem seed_exact (image : Image) :
    fragmentAt image 208 zeroPad = true ∧
    fragmentAt image 228 loadMessage = true ∧
    fragmentAt image 260 putLength = true := by
  cases image <;> decide +kernel

theorem block_exact (image : Image) :
    fragmentAt image 336 firstBlock = true ∧
    fragmentAt image 368 putIndex = true ∧
    fragmentAt image 436 clip = true ∧
    fragmentAt image 484 done = true := by
  cases image <;> decide +kernel

theorem loop_exact (image : Image) :
    fragmentAt image 492 nextBlock = true ∧
    fragmentAt image 564 [constant .x0 0] = true ∧
    fragmentAt image 568 (restoreCode 96) = true := by
  cases image <;> decide +kernel


theorem hash_exact (image : Image) (site : HashSite) :
    fragmentAt image (site.atPC-28) site.setup = true ∧
    decodeAt (routine image) site.atPC = some (site.call image) := by
  cases image <;> cases site <;> decide +kernel

#print axioms entry_exact
#print axioms tag_exact
#print axioms seed_exact
#print axioms block_exact
#print axioms loop_exact
#print axioms hash_exact

end Crypto.BlsXmd.ARM64
