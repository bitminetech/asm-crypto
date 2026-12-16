import Proofs.KzgFft.RISCVFinish

set_option autoImplicit false
namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.Kzg.Fft.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op runCode observations DataGrants scalar)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : CPU}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

open Crypto.Kzg.BatchInverse.RISCV64 (save_effect)
def pointers := setupOps.drop 14
def saveCode := setupOps.take 14
theorem capture_bytes : setup = saveCode ++ pointers := by decide +kernel
theorem saved_eq (s : CPU) : runCode saveCode s = Crypto.Kzg.BatchInverse.RISCV64.saved s := by rfl
def strideAt (c : Context) := c.base + BitVec.ofInt 64 Image.riscvStrideDelta
def Live (_ : CPU) := True
def entryEvents (c : Context) := observations setup c.entry

structure Initialized (c : Context) (s : CPU) : Prop where
  stack : s.reg 2#5 = c.frame.low
  vals : s.reg 9#5 = c.req.vals
  size : s.reg 18#5 = (savedMemory c.entry).read64 c.req.count
  roots : s.reg 19#5 = c.req.table
  flag : s.reg 20#5 = (savedMemory c.entry).read64 c.req.flag
  state : s.reg 10#5 = c.req.vals
  count : s.reg 11#5 = c.req.count
  stride : s.reg 12#5 = strideAt c
  memory : view s = savedMemory c.entry
  pc : s.pc = c.base + 48#64
  live : Live s

theorem initial_effect (c : Context) : Initialized c (captured c) := by
  have eq : captured c = runCode pointers (Crypto.Kzg.BatchInverse.RISCV64.saved c.entry) := by
    rw [captured,capture_bytes,← saved_eq]
    simp only [runCode,List.foldl_append]
  rw [eq]
  have h := save_effect c.entry
  constructor <;>
    simp (config := {decide := true}) [view,savedMemory,Live,runCode,pointers,setupOps,
    Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,Crypto.X25519.Invert.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,
    Crypto.RISCV64.memory_put,Crypto.RISCV64.reg_advance,Crypto.RISCV64.pc_advance,
    Crypto.RISCV64.memory_advance,BitVec.add_assoc,h.input,h.output,h.shared,h.dest,h.stack,h.pc,
    strideAt,Context.req,request,Context.base,Context.frame,layoutAt,Stack.low,Image.riscvStrideDelta]
  all_goals rfl

#print axioms initial_effect
end Crypto.Kzg.Fft.RISCV64
