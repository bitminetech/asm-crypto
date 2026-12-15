import Proofs.Secp256k1LiftX.RISCVInitRun
import Proofs.P256PointLoad.OtherCopyOne
import Proofs.P256PointLoad.CopyLimbs

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64.Linked (Replay)
open Crypto.RISCV64 (CPU Memory)
open Crypto.Poly1305.RISCV64 (Op execute scalar checkFragment)


open Crypto.P256.PointLoad (copyLimbs copy_limbs_effect)
open Crypto.P256.PointLoad.RISCV64 (copyOne)

namespace Candidate

def copyOffsets : List (Nat × Nat) := [(64,32),(72,40),(80,48),(88,56)]

def copyPiece (source target : Nat) : List Op :=
  [scalar (.load .double 5 2 (BitVec.ofNat 64 source)) 2,
   scalar (.store .double 5 9 (BitVec.ofNat 64 target)) 4]

def copyOne : List Op := copyOffsets.flatMap fun pos => copyPiece pos.1 pos.2

def copyMemory (s : CPU) (m : Memory) (pos : Nat × Nat) : Memory :=
  m.write64 (s.reg 9 + BitVec.ofNat 64 pos.2) (m.read64 (s.reg 2 + BitVec.ofNat 64 pos.1))

theorem copy_piece_effect (s : CPU) (source target : Nat) :
    execute (copyPiece source target) s =
      {s with
        mem := copyMemory s s.mem (source, target)
        regs := (s.put 5 (s.mem.read64 (s.reg 2 + BitVec.ofNat 64 source))).regs
        pc := s.pc + 6#64} := by
  simp (config := {decide := true}) [copyPiece, copyMemory, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
    Crypto.RISCV64.Width.store, CPU.advance, CPU.write, CPU.put, CPU.reg, BitVec.add_assoc]

structure CopyView (s out : CPU) : Prop where
  pc : out.pc = s.pc + 24#64
  memory : out.mem = copyOffsets.foldl (copyMemory s) s.mem
  preserved : ∀ r, r ≠ 5#5 → out.reg r = s.reg r

private theorem copy_execute_append (a b : List Op) (s : CPU) :
    execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

theorem copy_effect (s : CPU) : CopyView s (execute copyOne s) := by
  simp only [copyOne, copyOffsets, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    copy_execute_append, copy_piece_effect]
  constructor <;> simp (config := {decide := true}) [copyOffsets, copyMemory, CPU.reg, CPU.put, BitVec.add_assoc, Ne.symm]
  intro r distinct
  have off : 5 ≠ r.toNat := fun h => distinct (BitVec.eq_of_toNat_eq (by simpa using h.symm))
  simp [Vector.getElem_set, off]

end Candidate

def copyCode (y : Bool) := if y then Candidate.copyOne else copyOne

def copyOffset (y : Bool) : Nat := if y then 588 else 648
def copyWidth (y : Bool) : BitVec 64 := if y then 24#64 else 32#64
def copySource (y : Bool) (u : CPU) := if y then u.reg 2 + 64#64 else u.reg 27 + 40#64
def copyTarget (y : Bool) (u : CPU) := u.reg 9 + if y then 32#64 else 64#64

theorem copy_checked : ∀ y, checkedBlock (copyOffset y) (copyCode y) = true := by decide +kernel

structure Copied (y : Bool) (s t : CPU) : Prop where
  memory : t.mem = copyLimbs s.mem (copySource y s) (copyTarget y s)
  pc : t.pc = s.pc + copyWidth y
  stack : t.reg 2 = s.reg 2
  input : t.reg 18 = s.reg 18
  output : t.reg 9 = s.reg 9
  pool : t.reg 27 = s.reg 27
  tag : t.reg 19 = s.reg 19

theorem copy_effect (y : Bool) (s : CPU) :
    Copied y s (execute (copyCode y) s) := by
  cases y with
  | false =>
    have e := Crypto.P256.PointLoad.RISCV64.copy_effect s
    refine ⟨?_,e.pc,e.preserved _ (by decide),e.preserved _ (by decide),e.preserved _ (by decide),e.preserved _ (by decide),e.preserved _ (by decide)⟩
    simp only [copyCode,if_true,if_false,Bool.false_eq_true,e.memory,
      Crypto.P256.PointLoad.copyOffsets,Crypto.P256.PointLoad.RISCV64.copyMemory,copyLimbs,copySource,copyTarget,
      List.foldl_cons,List.foldl_nil,BitVec.add_assoc]
    rfl
  | true =>
    have e := Candidate.copy_effect s
    refine ⟨?_,e.pc,e.preserved _ (by decide),e.preserved _ (by decide),e.preserved _ (by decide),e.preserved _ (by decide),e.preserved _ (by decide)⟩
    simp only [copyCode,if_true,if_false,Bool.false_eq_true,e.memory,
      Candidate.copyOffsets,Candidate.copyMemory,copyLimbs,copySource,copyTarget,
      List.foldl_cons,List.foldl_nil,BitVec.add_assoc]
    rfl

end Crypto.Secp256k1.LiftX.RISCV64
