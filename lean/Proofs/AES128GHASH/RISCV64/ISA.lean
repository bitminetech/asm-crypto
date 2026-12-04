import Proofs.AES128GHASH.RISCV64.Loop
import Models.RISCV64SailDecodeAES

open AES128GHASH.Image

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU Access)
open LeanRV64D

inductive GhashOp where
  | aes (op : Crypto.AES128CTR.RISCV64.Op)
  | mask
  deriving DecidableEq

def GhashOp.width : GhashOp → Nat
  | .aes op => op.width
  | .mask => 4

def GhashOp.step : GhashOp → CPU → CPU
  | .aes op => op.step
  | .mask => execMask

def GhashOp.accesses (op : GhashOp) (s : CPU) : List Access :=
  match op with
  | .aes inner => inner.accesses s
  | .mask => [.fetch s.pc 4]

def decodeGhash (bytes : Array UInt8) : Option GhashOp :=
  if bytes = maskBytes then some .mask
  else (Crypto.AES128CTR.RISCV64.decodeChunk bytes).map .aes

def projectGhash (decoded : Nat × instruction) : Option GhashOp :=
  match decoded with
  | (width, .Make_instruction_S (.SHIFTIOP (amount, .Regidx source, .Regidx target, .SRAI))) =>
    if width = 4 ∧ amount = 63#6 ∧ source = 14#5 ∧ target = 30#5 then some .mask else none
  | other => (Crypto.RISCV64.SailPort.polyInstruction other).map (fun op => .aes (.core op))

def cycleCode : List GhashOp := (.mask :: tail.map .aes) ++ latch.map .aes

theorem cycle_code_decodes :
    ((riscv64.filter fun (off, _) => 0x208 ≤ off && off < 0x24c).map Prod.snd).mapM
      decodeGhash = some cycleCode := by decide +kernel

def runGhash (ops : List GhashOp) (s : CPU) : CPU :=
  ops.foldl (fun state op => op.step state) s

private theorem run_aes (ops : List Crypto.AES128CTR.RISCV64.Op) (s : CPU) :
    runGhash (ops.map .aes) s = runDecoded ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i is ih =>
    exact ih (i.step s)

private theorem runGhash_append (front back : List GhashOp) (s : CPU) :
    runGhash (front ++ back) s = runGhash back (runGhash front s) := by
  simp only [runGhash, List.foldl_append]

private theorem runGhash_cons (head : GhashOp) (rest : List GhashOp) (s : CPU) :
    runGhash (head :: rest) s = runGhash rest (head.step s) := rfl

theorem run_cycle_code (s : CPU) : runGhash cycleCode s = cycle s := by
  simp only [cycleCode, runGhash_append, runGhash_cons, run_aes, GhashOp.step, cycle, body]

#print axioms cycle_code_decodes
#print axioms run_cycle_code
end AES128GHASH.RV64
