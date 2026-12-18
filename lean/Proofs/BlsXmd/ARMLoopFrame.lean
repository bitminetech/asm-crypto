import Proofs.BlsXmd.ARMAfter
import Proofs.BlsXmd.ARMSliceCopy

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 790000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.Baseline
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_sp view_live view_pc view_mem view_scoped code_view)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (Replay localInstruction checkStraightLine_permitted)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion)
open Crypto.Kzg.Challenge.ARM64 (linked_readable)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.ARM64.SHA (PreservedVectors)
open EthLib.Cryptography.Bls.HashToCurve (i2osp)

variable {c : Context} {p : Plan c} {s t u : CPU} {i j n : Nat}
  {site : HashSite} {events : List InstructionObservation} {a : ByteArray}

structure Plain (s t : CPU) : Prop where
  platform : t.readReg64 (.gpr 18#5) = s.readReg64 (.gpr 18#5)
  vectors : t.vregs = s.vregs
  flags : t.fpsr = s.fpsr
  thread : t.tpidrEl0 = s.tpidrEl0

def Untouched (p : Plan c) (s t : CPU) : Prop :=
  ∀ r : Region, r.Disjoint (stackRegion p.sp 416) → r.Disjoint p.work →
    r.Disjoint p.uniform → Same s.mem t.mem r

structure Frame (p : Plan c) (s t : CPU) : Prop where
  platform : t.readReg64 (.gpr 18#5) = s.readReg64 (.gpr 18#5)
  vectors : PreservedVectors s t
  scalar : c.image.fast = false → t.vregs = s.vregs
  flags : t.fpsr = s.fpsr
  thread : t.tpidrEl0 = s.tpidrEl0
  away : Untouched p s t

theorem Frame.trans (h : Frame p s t) (g : Frame p t u) : Frame p s u :=
  ⟨g.platform.trans h.platform,g.vectors.trans h.vectors,fun f => (g.scalar f).trans (h.scalar f),
   g.flags.trans h.flags,g.thread.trans h.thread,fun r a b d =>
     (h.away r a b d).trans (g.away r a b d)⟩

theorem Plain.frame (h : Plain s t) (keep : Untouched p s t) : Frame p s t :=
  ⟨h.platform,vector_registers h.vectors,fun _ => h.vectors,h.flags,h.thread,keep⟩

theorem Plain.unchanged (h : Plain s t) (eq : t.mem = s.mem) : Frame p s t :=
  h.frame (by intro r _ _ _; rw [eq];exact Same.refl _ _)

theorem Plain.work (h : Plain s t) (w : Writes s.mem t.mem (addr p.work.base i) n)
    (size : i+n ≤ p.work.bytes) : Frame p s t :=
  h.frame (fun _ _ sep _ => w.apart p.window.valid size sep)

theorem Plain.out (h : Plain s t) (w : Writes s.mem t.mem (addr p.uniform.base i) n)
    (size : i+n ≤ p.uniform.bytes) : Frame p s t :=
  h.frame (fun _ _ _ sep => w.apart p.valid size sep)

theorem Plain.trans (h : Plain s t) (g : Plain t u) : Plain s u :=
  ⟨g.platform.trans h.platform,g.vectors.trans h.vectors,g.flags.trans h.flags,g.thread.trans h.thread⟩

theorem copy_plain (dst : Bool) (s : CPU) (n : Nat) : Plain s (copied dst s n) := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    rw [copied]
    apply ih.trans
    cases dst <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem call_frame (h : Stable p (c.cpu s)) (run : c.Call s t site a events) :
    Frame p (c.cpu s) (c.cpu t) := by
  have abi := run.result.abi
  have entry : Plain (c.cpu s) (site.entry c.image c.base (c.cpu s)) := ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨kept_reg run 0,abi.vectors.trans (vector_registers entry.vectors),
    fun f => (abi.scalar f).trans entry.vectors,abi.fpsr.trans entry.flags,
    abi.threadPointer.trans entry.thread,fun r a b _ => call_away h run r a b⟩

structure Progress (p : Plan c) (s : CPU) (i : Nat) : Prop where
  stable : Stable p s
  material : Material p s.mem
  output : Published p s.mem i
  active : i < rounds p.n
  counter : s.readReg64 .x27 = BitVec.ofNat 64 (i+1)
  position : s.readReg64 .x28 = BitVec.ofNat 64 (written p.n i)

structure RoundStart (p : Plan c) (s : CPU) (i : Nat) : Prop extends Progress p s i where
  pc : s.pc = addr c.base 368
  previous : Holds s.mem p.data (Crypto.BlsXmd.previous p.seed p.suffix i)

structure BlockReady (p : Plan c) (s : CPU) (i : Nat) : Prop extends Progress p s i where
  pc : s.pc = addr c.base 404
  payload : Holds s.mem p.data (p.pre i)
  cursor : s.readReg64 .x10 = addr p.data (p.pre i).size

structure Hashed (p : Plan c) (s : CPU) (i : Nat) : Prop extends Progress p s i where
  pc : s.pc = addr c.base 436
  digest : Holds s.mem (addr p.work.base 40) (sha (p.pre i))

#print axioms Frame.trans
#print axioms Plain.frame
#print axioms Plain.unchanged
#print axioms Plain.work
#print axioms Plain.out
#print axioms Plain.trans
#print axioms copy_plain
#print axioms call_frame

end Crypto.BlsXmd.ARM64
