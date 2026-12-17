import Proofs.KzgProofImpl.RISCVLinearPass
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

open EthLib.Cryptography.Kzg (TrustedSetup)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
variable {st st' : TrustedSetup} {rom : Region → Prop}
variable {es fs gs : List (List Access)}
variable {j : Session c} {j' : Session d}

open Crypto.RISCV64 (Addr BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope)
open Crypto.BlsG1Mul.Standard.RISCV64 (restore_replay)
open Crypto.HMACSHA256.RISCV64 (within_scope)

structure LinearLoaded (j : Session c) (u : CPU) (mem : Arm64.Memory) : Prop where
  code : Loaded (G1Lincomb.RISCV64.images u) mem
  place : ∀ r, ChunkCodePlacement ((G1Lincomb.RISCV64.images u).bytes r)
    ((G1Lincomb.RISCV64.images u).address r) mem
  held : ∀ p, G1Lincomb.RISCV64.codeBytes u p → j.area.protected p

def LinearCode (j : Session c) := ∀ u : CPU, u.pc = Edge.receiver c.base .linear →
    ∀ mem, LoadedROM j mem → LinearLoaded j u mem

theorem LinearPass.active (p : LinearPass c st u t gs) (j : Session c) (h : Active c u) : Active c t := by
  have stable := p.preserved
  have read (q) (can : u.mem.canRead q 1 = true) : t.mem.canRead q 1 = true := by
    simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using
      p.path.keeps_access (.read q .byte) (by simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using can)
  have fixed (r : Piece) (i : Nat) (hi : i < byteLength ((images c.base).bytes r)) :
      t.mem.cells ((images c.base).address r + BitVec.ofNat 64 i) =
      u.mem.cells ((images c.base).address r + BitVec.ofNat 64 i) := by
    have no (x : j.area.exclusive ((images c.base).address r + BitVec.ofNat 64 i)) :=
      j.separate _ x (.inr (j.held _ ⟨r,i,Nat.lt_of_lt_of_le hi (Nat.le_add_right _ 2),rfl⟩))
    exact stable.frame _ (fun x => no (.inl x)) (fun x => no (.inr x))
  have code : Loaded (images c.base) t.mem := by
    refine ⟨fun r i hi => (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _
      (fixed r i hi))).trans (h.ready.code.bytes r i hi),?_⟩
    intro r i hi
    simpa only [Arm64.Memory.perm,fixed r i hi] using h.ready.code.readOnly r i hi
  exact ⟨h.ready.transport p.path.keeps_permissions read code stable.frame,
    fun q hq => (stable.saved q hq).trans (h.saved q hq)⟩

theorem Transit.progress_linear (a : Transit c .linear s u es)
    (before : Progress j fs u) (im : LinearCode j) (p : LinearPass c st u t gs) :
    Progress j (fs ++ gs) t ∧ Active c t := by
  obtain ⟨v,m,mem,h⟩ := before
  have code := im u a.push.pc _ h.held.actual
  have pre := im u a.push.pc _ h.held.image
  have rights : Allowed j gs := by
    have walk := p.path
    have x : Replay (G1Lincomb.RISCV64.images u) (Evaluate.RISCV64.restrictedCPU j.area v) gs t :=
      Eq.mp (congrArg (fun z => Replay (G1Lincomb.RISCV64.images u) z gs t) h.held.seen) walk
    exact x.borrowed_accesses (restricted_scope j.area v.mem)
  obtain ⟨serial,q,eq,frame⟩ := restore_replay p.path v h.held.seen
  obtain ⟨out,path,same⟩ := q.scheduled j.schedule fs.length h.held.agree
    (fun i hi a ha => within_scope (rights i hi a ha))
    (fun i k hk => code.held _ ⟨i,k,Nat.lt_of_lt_of_le hk (Nat.le_add_right _ 2),rfl⟩)
  obtain ⟨fin,sail,done,stable⟩ := G1Lincomb.RISCV64.scheduled_transfer_preserves_system u path code.code
    code.place code.held j.ram rights (j.board.of_system h.system) h.state
  have outEq : {t with mem := out.mem} = out := by
    rw [eq]
    change ({pc := serial.pc,regs := serial.regs,mem := out.mem} : CPU) = out
    rw [same.pc,same.registers]
  refine ⟨⟨serial,fin,out.mem,?_,h.allowed.append rights,⟨eq,?_,?_⟩,?_,h.system.trans stable,?_⟩,p.active j a.push.active⟩
  · rw [outEq];exact .linear (u := {u with mem := mem}) u rfl h.path sail
  · rw [outEq];exact same
  · intro q hq
    exact (frame q (fun x => j.separate q x hq)).trans (h.held.shared q hq)
  · rw [outEq];exact done
  · intro i hi
    have reg : v.reg i = u.reg i := by rw [h.held.seen];rfl
    rw [eq]
    exact (G1Lincomb.RISCV64.replay_platform u v serial q pre.code i hi).trans (reg.trans (h.platform i hi))

theorem Progress.image (a : Progress j fs u) (p : Addr) (hp : j.rom p) :
    u.mem.cells p = c.entry.mem.cells p := by
  obtain ⟨v,m,mem,h⟩ := a
  rw [h.held.seen,j.seen]
  simp only [Evaluate.RISCV64.restrictedCPU,Crypto.BlsFp6Mul.RISCV64.view_mem,restrictMem,h.held.image p hp]


end Crypto.Kzg.ProofImpl.RISCV64
