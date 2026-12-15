import Proofs.Secp256k1Decompress.RISCVStart

namespace Crypto.Secp256k1.Decompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64.Linked (Replay)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.X25519.Add.RISCV64 (scalar)
open DecompressImage.RISCV64 (liftSite liftTarget affineSite affineTarget)

inductive Child where
  | lift
  | affine

def Child.arguments : Child → List Op
  | .lift => []
  | .affine => [scalar (.add 10 0 2) 2, scalar (.addi 11 2 96) 2]

def Child.offset : Child → Nat
  | .lift => 36
  | .affine => 44

def Child.site : Child → Nat
  | .lift => liftSite
  | .affine => affineSite

def Child.target : Child → Nat
  | .lift => liftTarget
  | .affine => affineTarget

def Child.ops (c : Child) : List Op :=
  c.arguments ++ [.core (.core (.jal 1 (BitVec.ofNat 64 (c.target - c.site))))]

def Child.entered (c : Child) (s : CPU) := execute c.ops s

structure ChildEntered (c : Child) (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 c.target
  link : t.reg 1 = base + BitVec.ofNat 64 (c.site + 4)
  stack : t.reg 2 = s.reg 2
  first : t.reg 10 = match c with | .lift => s.reg 10 | .affine => s.reg 2
  result : t.reg 11 = match c with | .lift => s.reg 11 | .affine => s.reg 2 + 96#64
  destination : t.reg 18 = s.reg 18
  memory : t.mem = s.mem

theorem Child.entry (c : Child) {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 c.offset) : ChildEntered c base s (c.entered s) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  cases c <;> constructor <;> simp (config := {decide := true}) [Child.entered, Child.arguments, Child.ops,
    Child.offset, Child.site, Child.target, liftSite, affineSite, liftTarget, affineTarget, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    pc, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

theorem Child.replay (k : Child) {base : Addr} {s u : CPU} {trace} (c : Invocation base s)
    (path : Replay (imagesAt base) s trace u)
    (pc : u.pc = base + BitVec.ofNat 64 k.offset) :
    Replay (imagesAt base) u (blockTrace k.ops u) (k.entered u) := by
  apply c.block path _ pc
  · cases k
    · exact ⟨rfl,trivial⟩
    · exact ⟨rfl,rfl,rfl,trivial⟩
  · cases k <;> decide +kernel

end Crypto.Secp256k1.Decompress.RISCV64
