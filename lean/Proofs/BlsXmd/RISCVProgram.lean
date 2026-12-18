import Proofs.BlsXmd.RISCVDecode
import Proofs.Poly1305.RISCV64Fragments
import Proofs.HMACSHA256.RISCV64Frame

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
namespace Crypto.BlsXmd.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Instruction Width Branch Memory)
open Crypto.Poly1305.RISCV64 (Op checkFragment fragment_replay Replay execute CodeGrants
  loaded DataGrants)
open Crypto.HMACSHA256.RISCV64 (enterCode returnCode enteredFrame restoredFrame)

def lift (i : Crypto.HMACSHA256.RISCV64.Op) : Op := .core (.core i)
def ins (op : Crypto.RISCV64.Op) (n : Nat := 4) : Op := lift (.scalar ⟨op,n⟩)
def mov (d a : Reg) := ins (.add d 0 a) 2
def li (d : Reg) (n : Addr) (w : Nat := 2) := ins (.addi d 0 n) w
def add (d a : Reg) (n : Addr) (w : Nat := 4) := ins (.addi d a n) w
def ld (d a : Reg) (n : Addr) := ins (.load .double d a n)
def sd (d a : Reg) (n : Addr) := ins (.store .double d a n)
def sb (d a : Reg) (n : Addr) := ins (.store .byte d a n)
def lbu (d a : Reg) (n : Addr) := ins (.load .byte d a n)
def br (b : Branch) (a z : Reg) (n : Addr) := ins (.branch b a z n)

def save := (enterCode .key).map lift
def restore := (returnCode .key).map lift
def arguments := [mov 9 10,ld 19 12 0,add 20 13 8,add 21 14 24,li 5 24,sd 5 14 8,sd 19 14 16]
def testTag := [ld 22 11 8,ld 23 11 16,ins (.add 22 22 11) 2,add 24 20 360,li 5 255 4,
  br .geu 5 23 104]
def longTag := [ins (.auipc 5 32768),add 5 5 (-218),ld 6 5 0,sd 6 24 0,ld 6 5 8,sd 6 24 8,
  lbu 6 5 16,sb 6 24 16,add 6 24 17,mov 28 23]
def shortTag := [add 6 20 64,mov 28 23]
def hashedTag := [li 23 32 4,ins (.jump 30) 2]
def skip := br .eq 28 0 22
def cycle (tag : Bool) :=
  let src := if tag then 22#5 else 7#5
  [lbu 5 src 0,sb 5 6 0,add src src 1 2,add 6 6 1 2,add 28 28 (-1) 2,br .ne 28 0 (-14)]
def sealTag := [add 5 20 64,ins (.add 5 5 23) 2,sb 23 5 0,add 23 23 1 2,sd 23 20 328]
def beginZero := [mov 30 24,li 7 8]
def zeroWord := [sd 0 30 0,add 30 30 8 2,add 7 7 (-1) 2,br .ne 7 0 (-8)]
def loadMessage := [add 6 24 64,ld 7 9 8,ld 28 9 16,ins (.add 7 7 9) 2]
def suffix := [add 7 20 64,ld 28 20 328]
def putLength := [ins (.srli 5 19 8),sb 5 6 0,sb 19 6 1,sb 0 6 2,add 6 6 3 2] ++ suffix
def beginSeed := [mov 29 20,add 30 20 360,li 7 4]
def seedWord := [ld 28 29 0,sd 28 30 0,add 29 29 8 2,add 30 30 8 2,add 7 7 (-1) 2,br .ne 7 0 (-14)]
def firstBlock := [li 25 1,li 26 0]
def putIndex := [add 6 24 32,sb 25 6 0,add 6 6 1 2] ++ suffix
def clip := [lift (.sub 28 19 26),li 5 32 4,br .ltu 28 5 6]
def fullBlock := [mov 28 5]
def publish := [ins (.add 6 21 26),add 7 20 32,ins (.add 26 26 28) 2]
def done := br .geu 26 19 72
def xorAt (off : Addr) :=
  [ld 5 20 off,ld 6 20 (off+32),ins (.xor 5 5 6),sd 5 24 off]
def nextBlock := [add 25 25 1 2] ++ xorAt 0 ++ xorAt 8 ++ xorAt 16 ++ xorAt 24 ++ [ins (.jump (-190)) 2]

inductive HashSite where
  | dst | seed | block
  deriving DecidableEq

def HashSite.atPC : HashSite → Nat
  | .dst => 164
  | .seed => 346
  | .block => 450

def HashSite.setup (site : HashSite) :=
  let measure := if site = .dst then add 29 23 17 else lift (.sub 29 6 24)
  let dest := match site with
    | .dst => add 11 20 64
    | .seed => mov 11 20
    | .block => add 11 20 32
  [measure,add 10 20 336,add 30 29 24,sd 30 10 0,li 30 24,sd 30 10 8,sd 29 10 16,dest]

def HashSite.call (site : HashSite) (image : Image) :=
  lift (.jal 1 (BitVec.ofInt 64 (image.artifact.shaDelta - site.atPC)))

def HashSite.start : HashSite → Nat
  | .dst => 134
  | .seed => 318
  | .block => 420

def fragmentAt (image : Image) := checkFragment image.chunks

theorem entry_exact (image : Image) :
    fragmentAt image 0 save = true ∧
    fragmentAt image 28 arguments = true ∧
    fragmentAt image 52 testTag = true := by
  cases image <;> decide +kernel

theorem tag_exact (image : Image) :
    fragmentAt image 74 longTag = true ∧
    fragmentAt image 168 hashedTag = true ∧
    fragmentAt image 174 shortTag = true ∧
    fragmentAt image 202 sealTag = true := by
  cases image <;> decide +kernel

theorem seed_exact (image : Image) :
    fragmentAt image 218 beginZero = true ∧
    fragmentAt image 222 zeroWord = true ∧
    fragmentAt image 234 loadMessage = true ∧
    fragmentAt image 270 putLength = true := by
  cases image <;> decide +kernel

theorem first_exact (image : Image) :
    fragmentAt image 350 beginSeed = true ∧
    fragmentAt image 358 seedWord = true ∧
    fragmentAt image 376 firstBlock = true ∧
    fragmentAt image 380 putIndex = true := by
  cases image <;> decide +kernel

theorem output_exact (image : Image) :
    fragmentAt image 454 clip = true ∧
    fragmentAt image 466 fullBlock = true ∧
    fragmentAt image 468 publish = true ∧
    fragmentAt image 500 [done] = true := by
  cases image <;> decide +kernel

theorem loop_exact (image : Image) :
    fragmentAt image 504 nextBlock = true ∧
    fragmentAt image 572 [li 10 0] = true ∧
    fragmentAt image 574 restore = true := by
  cases image <;> decide +kernel


theorem hash_exact (image : Image) (site : HashSite) :
    fragmentAt image site.start site.setup = true ∧
    fragmentAt image site.atPC [site.call image] = true := by
  cases image <;> cases site <;> decide +kernel

inductive CopySite where
  | oversize | short | message | seed | block | output
  deriving DecidableEq

def CopySite.offset : CopySite → Nat
  | .oversize => 112
  | .short => 180
  | .message => 248
  | .seed => 296
  | .block => 398
  | .output => 478

def CopySite.tag : CopySite → Bool
  | .oversize | .short => true
  | _ => false

theorem copy_exact (image : Image) (site : CopySite) :
    fragmentAt image site.offset [skip] = true ∧
    fragmentAt image (site.offset+4) (cycle site.tag) = true := by
  cases image <;> cases site <;> decide +kernel

#print axioms entry_exact
#print axioms tag_exact
#print axioms seed_exact
#print axioms first_exact
#print axioms output_exact
#print axioms loop_exact
#print axioms hash_exact
#print axioms copy_exact

end Crypto.BlsXmd.RISCV64
