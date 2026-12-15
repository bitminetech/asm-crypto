import Proofs.Secp256k1LiftX.X86InitRun
import Proofs.P256PointLoad.OtherCopyOne
import Proofs.P256PointLoad.CopyLimbs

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
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (q_trunc)

open Crypto.P256.PointLoad (copyLimbs copy_limbs_effect)
open Crypto.X86_64 (byteView_write64)
open Crypto.P256.PointLoad.X86_64 (copyOne)

namespace Candidate

def copyOffsets : List (Nat × Nat) := [(64,32),(72,40),(80,48),(88,56)]

def copyPiece (source target : Nat) : List Instr :=
  [⟨.mov .q (.reg .rax) (.mem (fromReg .rsp (BitVec.ofNat 64 source))), 5⟩,
   ⟨.mov .q (.mem (fromReg .rbx (BitVec.ofNat 64 target))) (.reg .rax), 4⟩]

def copyOne : List Instr := copyOffsets.flatMap fun pos => copyPiece pos.1 pos.2

def copyMemory (s : Cpu) (m : Mem) (pos : Nat × Nat) : Mem :=
  m.writeSize .q (s.regs.get .rbx + BitVec.ofNat 64 pos.2)
    (m.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 pos.1))

theorem copy_piece_effect (s : Cpu) (source target : Nat) (live : s.ms = none) :
    execute (copyPiece source target) s =
      {s with
        mem := copyMemory s s.mem (source, target)
        regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get .rsp + BitVec.ofNat 64 source))
        rip := s.rip + 9#64} := by
  simp only [copyPiece, execute, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_mem _ _ _ live rfl]
  simp (config := {decide := true}) [copyMemory, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset,
    fromReg, Regs.get_set_ne, Value.writeView, q_trunc, BitVec.add_assoc]

structure CopyView (s out : Cpu) : Prop where
  rip : out.rip = s.rip + 36#64
  memory : out.mem = copyOffsets.foldl (copyMemory s) s.mem
  preserved : ∀ r, r ≠ .rax → out.regs.get r = s.regs.get r
  running : out.ms = none

theorem copy_effect (s : Cpu) (live : s.ms = none) : CopyView s (execute copyOne s) := by
  simp only [copyOne, copyOffsets, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    Crypto.Poly1305.X86_64.execute_append]
  simp (config := {decide := true}) only [copy_piece_effect, live]
  constructor <;> simp (config := {decide := true}) [copyOffsets, copyMemory, Regs.get_set_ne,
    Ne.symm, BitVec.add_assoc, live]
  intro r distinct
  simp [Regs.get_set_ne, Ne.symm distinct]

end Candidate

def copyCode (y : Bool) := if y then Candidate.copyOne else copyOne

def copyOffset (y : Bool) : Nat := if y then 405 else 526
def copyWidth (y : Bool) : BitVec 64 := if y then 36#64 else 32#64
def copySource (y : Bool) (u : Cpu) := if y then u.regs.get .rsp + 64#64 else u.regs.get .r15 + 40#64
def copyTarget (y : Bool) (u : Cpu) := u.regs.get .rbx + if y then 32#64 else 64#64

theorem copy_checked : ∀ y, checkPath (copyOffset y) (copyCode y) = true := by decide +kernel

structure Copied (y : Bool) (s t : Cpu) : Prop where
  memory : (byteView t.mem) = copyLimbs (byteView s.mem) (copySource y s) (copyTarget y s)
  pc : t.rip = s.rip + copyWidth y
  stack : t.regs.get .rsp = s.regs.get .rsp
  input : t.regs.get .rbp = s.regs.get .rbp
  output : t.regs.get .rbx = s.regs.get .rbx
  pool : t.regs.get .r15 = s.regs.get .r15
  tag : t.regs.get .r12 = s.regs.get .r12
  live : t.ms = none

theorem copy_effect (y : Bool) (s : Cpu) (live : s.ms = none) :
    Copied y s (execute (copyCode y) s) := by
  cases y with
  | false =>
    have e := Crypto.P256.PointLoad.X86_64.copy_effect s live
    refine ⟨?_,e.rip,e.preserved _ (by decide),e.preserved _ (by decide),e.preserved _ (by decide),e.preserved _ (by decide),e.preserved _ (by decide),e.running⟩
    simp only [copyCode,if_true,if_false,Bool.false_eq_true,e.memory,
      Crypto.P256.PointLoad.copyOffsets,Crypto.P256.PointLoad.X86_64.copyMemory,copyLimbs,copySource,copyTarget,
      List.foldl_cons,List.foldl_nil,byteView_write64,byteView_read64,BitVec.add_assoc]
    rfl
  | true =>
    have e := Candidate.copy_effect s live
    refine ⟨?_,e.rip,e.preserved _ (by decide),e.preserved _ (by decide),e.preserved _ (by decide),e.preserved _ (by decide),e.preserved _ (by decide),e.running⟩
    simp only [copyCode,if_true,if_false,Bool.false_eq_true,e.memory,
      Candidate.copyOffsets,Candidate.copyMemory,copyLimbs,copySource,copyTarget,
      List.foldl_cons,List.foldl_nil,byteView_write64,byteView_read64,BitVec.add_assoc]
    rfl

end Crypto.Secp256k1.LiftX.X86_64
