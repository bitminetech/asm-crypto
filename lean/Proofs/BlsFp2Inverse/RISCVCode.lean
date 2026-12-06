import Proofs.BlsFp2Inverse.CallSites
import Proofs.Poly1305.RISCV64CallerFrame
import Proofs.BlsFp12Conjugate.RISCVCode

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.RISCV64 (Addr Reg)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)
open Crypto.Poly1305.RISCV64 (scalar)

def move (dst src : Reg) : Op := .core (scalar (.add dst 0 src) 2)
def addImmediate (dst src : Reg) (disp : Addr) (width : Nat) : Op :=
  .core (scalar (.addi dst src disp) width)

def storeSlot (src : Reg) (offset : Addr) : Op :=
  .core (scalar (.store .double src 2 offset) 2)

def enter : List Op :=
  [addImmediate 2 2 (-128#64) 2,
   storeSlot 1 96,
   storeSlot 9 104,
   storeSlot 18 112,
   move 9 11, move 18 10]

def leave : List Op :=
  [addImmediate 10 0 0 2,
   .core (scalar (.load .double 1 2 96) 2),
   .core (scalar (.load .double 9 2 104) 2),
   .core (scalar (.load .double 18 2 112) 2),
   addImmediate 2 2 128 2, .core (scalar .ret 2)]

def address (dst : Reg) (slot : Slot) : Op :=
  let (base, width, offset) := match slot with
    | .input n => (18, 4, n)
    | .temporary n => (2, 2, n)
    | .output n => (9, 4, n)
  if offset = 0 then move dst base
  else addImmediate dst base (BitVec.ofNat 64 offset) width

def arguments (site : Site) : List Op :=
  (List.zip [10, 11, 12] site.arguments).map fun (reg, slot) => address reg slot

def call (site : Site) : Op :=
  .core (.core (.core (.jal 1 (BitVec.ofInt 64 (site.operation.rvDelta - site.rvOffset)))))

def code : List Op :=
  enter ++ (sites.map (fun site => arguments site ++ [call site])).flatten ++ leave

theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by decide +kernel

end Crypto.BlsFp2Inverse.RISCV64
