import Models.X25519MulA24Image
import Proofs.X25519Add.RISCV64Program
import Proofs.Poly1305.RISCV64LeafPath

namespace Crypto.X25519.MulA24.RISCV64

open Crypto.RISCV64 (Addr Reg CPU)
open Crypto.Poly1305.RISCV64 (Op decodeChunk LeafImage checkLeafPath)
open Crypto.X25519.Add.RISCV64 (scalar stores)

def constant : List Op :=
  [scalar (.addi 17 0 122880) 2, scalar (.addi 17 17 (-1215)) 4]

def lowProduct : List Op :=
  [scalar (.load .double 5 11 0) 4, .mul false 13 5 17, .mul true 28 5 17]

def scaleColumn (d : Reg) (off : Addr) : List Op :=
  [scalar (.load .double 5 11 off) 4, .mul false d 5 17, .mul true 6 5 17,
   scalar (.add d d 28) 2, .sltu 28 d 28, scalar (.add 28 28 6) 2]

def scale : List Op := constant ++ lowProduct ++ scaleColumn 14 8 ++ scaleColumn 15 16 ++ scaleColumn 16 24

def foldTop : List Op :=
  [scalar (.addi 17 0 38) 4, .mul false 28 28 17, scalar (.add 13 13 28) 2, .sltu 5 13 28,
   scalar (.add 14 14 5) 2, .sltu 5 14 5, scalar (.add 15 15 5) 2, .sltu 5 15 5,
   scalar (.add 16 16 5) 2, .sltu 5 16 5]

def foldLast : List Op := [.mul false 5 5 17, scalar (.add 13 13 5) 2]

def program : List Op := scale ++ foldTop ++ foldLast ++ stores ++ [scalar .ret 2]

set_option maxRecDepth 8192 in
theorem exact_program : instructions.mapM decodeChunk = some program := by decide +kernel

def leaf : LeafImage := ⟨instructions, 11, 10, 32, 32, .double⟩

set_option maxRecDepth 8192 in
theorem path_checked : checkLeafPath leaf 0 program = true := by decide +kernel

end Crypto.X25519.MulA24.RISCV64
