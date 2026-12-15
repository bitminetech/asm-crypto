import Proofs.Secp256k1LiftX.X86RootScan

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (writeLimbs wordAt WriteBlock)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Poly1305.X86_64 (storeImmediate store_immediate_effect)
open Crypto.X86_64 (byteView_write64)

def initCode : Bool → List Instr
  | true => [storeImmediate .rsp 128 1 12,storeImmediate .rsp 136 0 12,
      storeImmediate .rsp 144 0 12,storeImmediate .rsp 152 0 12]
  | false => [storeImmediate .rsp 160 0 12,storeImmediate .rsp 168 0 12,
      storeImmediate .rsp 176 0 12,storeImmediate .rsp 184 0 12]

def initOffset (one : Bool) : Nat := if one then 331 else 453
def initSlot (one : Bool) : Slot := if one then .rawOne else .zero
def initWords (one : Bool) : Words := ⟨if one then 1#64 else 0#64,0,0,0⟩
def initAddress (one : Bool) : BitVec 64 := if one then 128#64 else 160#64
def initWidth (one : Bool) : BitVec 64 := if one then 48#64 else 48#64

theorem init_checked : ∀ b, checkPath (initOffset b) (initCode b) = true := by decide +kernel

structure Initialized (one : Bool) (s t : Cpu) : Prop where
  memory : (byteView t.mem) = writeLimbs (byteView s.mem) (s.regs.get .rsp + initAddress one) (initWords one)
  pc : t.rip = s.rip + initWidth one
  stack : t.regs.get .rsp = s.regs.get .rsp
  input : t.regs.get .rbp = s.regs.get .rbp
  output : t.regs.get .rbx = s.regs.get .rbx
  pool : t.regs.get .r15 = s.regs.get .r15
  tag : t.regs.get .r12 = s.regs.get .r12
  live : t.ms = none

theorem initialize_slot (one : Bool) (s : Cpu) (live : s.ms = none) :
    Initialized one s (execute (initCode one) s) := by
  cases one <;> constructor <;>
    simp (config := {decide := true}) [initCode,initWidth,initAddress,initWords,execute,store_immediate_effect,live,
      writeLimbs,wordAt,writeWords,byteView_write64,BitVec.add_assoc]

end Crypto.Secp256k1.LiftX.X86_64
