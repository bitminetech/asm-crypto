import Proofs.Secp256k1LiftX.RISCVBlock
import Proofs.P256PointLoad.RISCVTrace

namespace Crypto.Secp256k1.LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.RISCV64.Linked (Replay)
open Crypto.P256.PointLoad (words_value_injective)
open Crypto.P256.PointLoad.RISCV64 (errorStatus scanWord xorCoordinate slotWords observations_public)
open Crypto.Poly1305.RISCV64 (Op scalar)
open Crypto.Secp256k1.ModPow.RISCV64 (liftProduct)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (Replay CodeGrants loaded execute checkFragment fragment_replay dataEvents
  dataEvents_append data_grants_of_events)
open Crypto.X25519.Add.RISCV64 (execute_append)


def finishReads (p : Addr) : List Access :=
  [96, 104, 112, 120, 32, 40, 48, 56].map (fun off => Access.read (p + off) .double)

theorem finish_observations (s : CPU) :
    dataEvents (compareOutput ++ [compareResult]) s = finishReads (s.reg 2) := by
  simp (config := {decide := true}) [compareOutput, finishReads, dataEvents_append, dataEvents, execute,
    scanWord, xorCoordinate, errorStatus, compareResult, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, BitVec.add_zero]


theorem observations_block (ops : List Op) (u : CPU) :
    blockTrace ops u = Crypto.AES128CTR.RISCV64.observations (ops.map Crypto.AES128CTR.RISCV64.Op.core) u := by
  induction ops generalizing u with
  | nil => rfl
  | cons op tail ih => exact congrArg (List.cons (op.accesses u)) (ih (op.step u))

theorem kept_branch (u : CPU) (r : Crypto.RISCV64.Reg) :
    (compareResult.step u).reg r = u.reg r := by
  simp [compareResult,scalar,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step]
  split <;> rfl

theorem Invocation.local_read {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {trace} (path : Replay (imagesAt base) s trace u)
    {p : BitVec 64}
    (stack : p = (localsArea s).base) (off : Nat) (aligned : off % 8 = 0) (fits : off + 8 ≤ 192) :
    (Access.read (p + BitVec.ofNat 64 off) .double).permitted u.mem = true := by
  have addr : p + BitVec.ofNat 64 off = (stackBuffer s).base + BitVec.ofNat 64 (240 + off) := by
    rw [stack,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
  rw [addr]
  exact (retain_read path c.stackRead).window _ (by omega) (by change 240 + off + 8 ≤ 544; omega)

theorem Invocation.local_write {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {trace} (path : Replay (imagesAt base) s trace u)
    {p : BitVec 64}
    (stack : p = (localsArea s).base) (off : Nat) (aligned : off % 8 = 0) (fits : off + 8 ≤ 192) :
    (Access.write (p + BitVec.ofNat 64 off) .double).permitted u.mem = true := by
  have addr : p + BitVec.ofNat 64 off = (stackBuffer s).base + BitVec.ofNat 64 (240 + off) := by
    rw [stack,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
  rw [addr]
  exact (retain_write path c.stackWrite).window _ (by omega) (by change 240 + off + 8 ≤ 544; omega)

theorem Invocation.scan_grants {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {trace} (path : Replay (imagesAt base) s trace u)
    (regs : Registers base s u) :
    Crypto.Poly1305.RISCV64.DataGrants (compareOutput ++ [compareResult]) u := by
  apply data_grants_of_events
  rw [finish_observations]
  intro event member
  obtain ⟨off,inside,rfl⟩ := List.mem_map.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c.local_read path regs.stack 96 (by decide) (by decide)
  · exact c.local_read path regs.stack 104 (by decide) (by decide)
  · exact c.local_read path regs.stack 112 (by decide) (by decide)
  · exact c.local_read path regs.stack 120 (by decide) (by decide)
  · exact c.local_read path regs.stack 32 (by decide) (by decide)
  · exact c.local_read path regs.stack 40 (by decide) (by decide)
  · exact c.local_read path regs.stack 48 (by decide) (by decide)
  · exact c.local_read path regs.stack 56 (by decide) (by decide)

theorem scan_checked : checkedBlock 520 (compareOutput ++ [compareResult]) = true := by decide +kernel

def rootTrace (u : CPU) := blockTrace (compareOutput ++ [compareResult]) u
def rootCheck (u : CPU) := execute (compareOutput ++ [compareResult]) u
def validRoot (s : CPU) := square (yMont (keyX s)) = rhsMont (keyX s)

attribute [local irreducible] compareOutput

theorem Invocation.check_root {base : BitVec 64} {s : CPU} (c : Invocation base s) {u : CPU} {trace}
    (path : Replay (imagesAt base) s trace u)
    (e : Engine base s u (throughRoot (keyX s)))
    (site : u.pc = base + BitVec.ofNat 64 (linkOffset 5)) :
    let v := rootCheck u
    Replay (imagesAt base) u (rootTrace u) v ∧
      Engine base s v (throughRoot (keyX s)) ∧ v.reg 10 = 5#64 ∧
      (validRoot s → v.pc = base + 566#64) ∧ (¬validRoot s → v.pc = base + 682#64) := by
  have sq := (e.holds .temporary (square (yMont (keyX s))) rfl).1
  have rhs := (e.holds .rightSide (rhsMont (keyX s)) rfl).1
  let v := execute compareOutput u
  have scan : OutputScan u v := scan_effect u
  have test : v.reg 14 = 0#64 ↔ validRoot s := by
    rw [show v.reg 14 = 0#64 ↔ _ from comparison_succeeds u,← words_value_injective.eq_iff]
    have lhs : slotWords u 96 = (work s).words u.mem .temporary := by
      unfold slotWords
      rw [e.regs.stack]
      rfl
    have right : slotWords u 32 = (work s).words u.mem .rightSide := by
      unfold slotWords
      rw [e.regs.stack]
      rfl
    rw [lhs,right,sq,rhs]; rfl
  have branch : rootCheck u = compareResult.step v := by rw [rootCheck,execute_append]; rfl
  obtain ⟨next,status,memory,stack⟩ := status_branch v
  refine ⟨c.block path scan_checked site (c.scan_grants path e.regs),?_,?_,?_,?_⟩
  · have mem : (rootCheck u).mem = u.mem := by
      rw [branch]
      exact memory.trans scan.memory
    refine ⟨?_, by rw [mem]; exact e.frame, by rw [mem]; exact e.holds⟩
    rw [branch]
    constructor
    · exact (kept_branch v _).trans (scan.stack.trans e.regs.stack)
    · exact (kept_branch v _).trans (scan.input.trans e.regs.input)
    · exact (kept_branch v _).trans (scan.output.trans e.regs.output)
    · exact (kept_branch v _).trans (scan.pool.trans e.regs.pool)
    · exact (kept_branch v _).trans (scan.tag.trans e.regs.tag)
  · rw [branch]; exact status.trans scan.status
  · intro ok
    rw [branch]
    rw [next,if_pos (test.mpr ok),scan.pc,site,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · intro ok
    rw [branch]
    rw [next,if_neg (mt test.mp ok),scan.pc,site,BitVec.add_assoc,BitVec.add_assoc]
    rfl

end Crypto.Secp256k1.LiftX.RISCV64
