import Proofs.KzgG1Fft.RISCVExit

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)


structure Context where
  entry : CPU
  k : Nat

abbrev Context.frame (c : Context) := layoutAt c.entry
abbrev Context.req (c : Context) := request c.entry c.k
abbrev Context.base (c : Context) := c.entry.pc
def captured (c : Context) := execute setup c.entry
open Crypto.X25519.Invert.RISCV64 (Op)
def pointers := setupOps.drop 14
theorem capture_bytes : setup = saveCode ++ pointers := by decide +kernel
def strideAt (c : Context) := c.base + BitVec.ofInt 64 Image.riscvStrideDelta
def Live (_ : CPU) := True
def entryEvents (c : Context) := observations setup c.entry

structure Initialized (c : Context) (s : CPU) : Prop where
  stack : s.reg 2#5 = c.frame.low
  vals : s.reg 9#5 = c.req.vals
  size : s.reg 18#5 = (savedMemory c.entry).read64 c.req.count
  roots : s.reg 19#5 = c.req.table
  state : s.reg 10#5 = c.req.vals
  count : s.reg 11#5 = c.req.count
  stride : s.reg 12#5 = strideAt c
  memory : view s = savedMemory c.entry
  pc : s.pc = c.base + 44#64
  live : Live s

theorem saved_initial (c : Context) (u : CPU) (h : SavedFrame c.entry u)
    (memory : u.mem = savedMemory c.entry) : Initialized c (execute pointers u) := by
  constructor <;>
    simp (config := {decide := true}) [view,memory,Live,execute,pointers,setupOps,
    Op.step,Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,Crypto.X25519.Invert.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,
    Crypto.RISCV64.memory_put,Crypto.RISCV64.reg_advance,Crypto.RISCV64.pc_advance,
    Crypto.RISCV64.memory_advance,BitVec.add_assoc,h.input,h.output,h.shared,h.dest,h.stack,h.pc,
    strideAt,Context.req,request,Context.base,Context.frame,layoutAt,Stack.low,Image.riscvStrideDelta]
  all_goals try rfl


theorem initial_effect (c : Context) : Initialized c (captured c) := by
  have eq : captured c = execute pointers (saved c.entry) := by
    rw [captured,capture_bytes]
    simp only [execute,saved,List.foldl_append]
  rw [eq]
  exact saved_initial c _ (save_effect c.entry) rfl
#print axioms initial_effect

end Crypto.Kzg.G1Fft.RISCV64
