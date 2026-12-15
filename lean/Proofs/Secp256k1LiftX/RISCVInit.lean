import Proofs.Secp256k1LiftX.RISCVRootScan

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64.Linked (Replay)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (writeLimbs wordAt WriteBlock)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.RISCV64 (reg_zero reg_put)
open Crypto.Poly1305.RISCV64 (Op scalar)

def initCode : Bool → List Op
  | true => [scalar (.addi 5 0 1) 2,scalar (.store .double 5 2 128) 2,scalar (.store .double 0 2 136) 2,
      scalar (.store .double 0 2 144) 2,scalar (.store .double 0 2 152) 2]
  | false => [scalar (.store .double 0 2 160) 2,scalar (.store .double 0 2 168) 2,
      scalar (.store .double 0 2 176) 2,scalar (.store .double 0 2 184) 2]

def initOffset (one : Bool) : Nat := if one then 566 else 626
def initSlot (one : Bool) : Slot := if one then .rawOne else .zero
def initWords (one : Bool) : Words := ⟨if one then 1#64 else 0#64,0,0,0⟩
def initAddress (one : Bool) : BitVec 64 := if one then 128#64 else 160#64
def initWidth (one : Bool) : BitVec 64 := if one then 10#64 else 8#64

theorem init_checked : ∀ b, checkedBlock (initOffset b) (initCode b) = true := by decide +kernel

structure Initialized (one : Bool) (s t : CPU) : Prop where
  memory : t.mem = writeLimbs s.mem (s.reg 2 + initAddress one) (initWords one)
  pc : t.pc = s.pc + initWidth one
  stack : t.reg 2 = s.reg 2
  input : t.reg 18 = s.reg 18
  output : t.reg 9 = s.reg 9
  pool : t.reg 27 = s.reg 27
  tag : t.reg 19 = s.reg 19

theorem initialize_slot (one : Bool) (s : CPU) :
    Initialized one s (execute (initCode one) s) := by
  have zero : s.reg 0#5 = 0#64 := reg_zero _
  cases one <;> constructor <;>
    simp (config := {decide := true}) [initCode,initWidth,initAddress,initWords,execute,scalar,
      Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
      reg_put,zero,BitVec.add_assoc]
  all_goals simp [reg_zero,Crypto.RISCV64.Width.store,writeLimbs,wordAt,writeWords,BitVec.add_assoc]

end Crypto.Secp256k1.LiftX.RISCV64
