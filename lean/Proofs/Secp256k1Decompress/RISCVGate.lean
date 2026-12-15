import Proofs.Secp256k1Decompress.RISCVLiftRun

namespace Crypto.Secp256k1.Decompress.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (frame_base_end regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.Secp256k1.ModPow.RISCV64 (Readable Writable)

open Crypto.X25519.Add.RISCV64 (scalar)

def gateCode := [scalar (.branch .ne 10 0 542) 4]

structure Branch (s t : CPU) : Prop where
  pc : t.pc = s.pc + if s.reg 10 = 0#64 then 4#64 else 542#64
  regs : t.regs = s.regs
  mem : t.mem = s.mem

theorem branch (s : CPU) : Branch s (execute gateCode s) := by
  by_cases h : s.regs[10] = 0#64
  all_goals constructor
  all_goals simp (config := {decide := true}) [gateCode,execute,scalar,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,h,BitVec.add_assoc]

def tested (t : CPU) := execute gateCode t
def gateTrace (t : CPU) := blockTrace gateCode t

structure Tested (base : BitVec 64) (s u : CPU) : Prop where
  pc : u.pc = base + (if u.reg 10 = 0#64 then 44#64 else 582#64)
  stack : u.reg 2 = (localsArea s).base
  destination : u.reg 18 = (outputBuffer s).base
  frame : sameOutside s u
  saved : savedIntact s u
  value : liftValue s u

attribute [local irreducible] liftValue decodedValue LiftX.lift

theorem Invocation.test_lift {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {tr}
    (path : Replay (imagesAt base) s tr u) (r : AfterLift base s u) :
    Replay (imagesAt base) u (gateTrace u) (tested u) ∧ Tested base s (tested u) := by
  have d : Branch u (tested u) := branch u
  have grants : Crypto.Poly1305.RISCV64.DataGrants gateCode u := ⟨rfl,trivial⟩
  refine ⟨c.block path (ops := gateCode) (off := 40) (by decide +kernel) r.pc grants,?_⟩
  have reg : ∀ i, (tested u).reg i = u.reg i := by
    intro i
    unfold CPU.reg; rw [d.regs]
  refine ⟨?_,(reg _).trans r.stack,(reg _).trans r.destination,?_,?_,?_⟩
  · rw [d.pc,r.pc,reg,BitVec.add_assoc]
    split <;> rfl
  · unfold sameOutside; rw [d.mem]; exact r.frame
  · unfold savedIntact; rw [d.mem]; exact r.spills
  · simp only [liftValue,reg,d.mem]
    simpa only [liftValue] using r.value

theorem Tested.reject {base : BitVec 64} {s t : CPU} (r : Tested base s t)
    (bad : LiftX.lift (inputBytes s) = none) : t.reg 10 = 5#64 ∧ t.pc = base + 582#64 := by
  have code := r.value
  simp only [liftValue,bad,decodedValue] at code
  exact ⟨code,by rw [r.pc,code,if_neg (by decide)]⟩

theorem Tested.accept {base : BitVec 64} {s t : CPU} (r : Tested base s t)
    {q : PointMul.Point} (ok : LiftX.lift (inputBytes s) = some q) :
    t.pc = base + 44#64 ∧ PointView t.mem (projective s).base q := by
  have code := r.value
  simp only [liftValue,ok,decodedValue] at code
  exact ⟨by rw [r.pc,code.1,if_pos rfl],code.2⟩

end Crypto.Secp256k1.Decompress.RISCV64
