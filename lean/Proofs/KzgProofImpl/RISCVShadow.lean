import Proofs.KzgProofImpl.RISCVHistory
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

open Crypto.RISCV64 (Addr MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope restrictMem restrictPerm view_mem view_register restricted_read64 restricted_read restricted_write)
open Crypto.BlsG1Mul.Standard.RISCV64 (restore_replay)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Kzg.Evaluate.RISCV64 (restrictedCPU owned_cells)
open Crypto.Kzg.Evaluate.RISCV64.DomainSerial (Flags)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (canExec_cells_eq)
variable {es fs gs : List (List Access)} {m n : Machine} {mem : Arm64.Memory} {a : Edge}

variable {j : Session c} {k' : Session d} {b : BorrowScope} {base : Addr}
open Crypto.Kzg.Domain.Qualified.RISCV64 (Call)

noncomputable def overlay (b : BorrowScope) (v t : CPU) : CPU := by
  classical
  exact {t with mem := ⟨fun p => if b.exclusive p then t.mem.cells p else v.mem.cells p⟩}

noncomputable def shadow (j : Session c) (b : BorrowScope) (v t : CPU) :=
  restrictedCPU j.area (overlay b v t)

variable {p : Addr}

theorem overlay_in (hp : b.exclusive p) :
    (overlay b v t).mem.cells p = t.mem.cells p := by simp [overlay,hp]

theorem overlay_out (hp : ¬b.exclusive p) :
    (overlay b v t).mem.cells p = v.mem.cells p := by simp [overlay,hp]

theorem RegionMap.inside (sub : RegionMap j b) (hp : b.exclusive p) :
    (shadow j b v t).mem.cells p = t.mem.cells p :=
  (owned_cells _ (overlay b v t) _ (sub.own p hp)).trans (overlay_in hp)

theorem Rel.outside (h : Rel j u v mem) (hp : ¬b.exclusive p) :
    (shadow j b v t).mem.cells p = u.mem.cells p := by
  rw [h.seen]
  simp only [shadow,restrictedCPU,view_mem,restrictMem,overlay_out hp]

theorem Rel.after (h : Rel j u v mem) (sub : RegionMap j b)
    (frame : ∀ p, j.area.protected p → ¬b.exclusive p → t.mem.cells p = mem.cells p) :
    Rel j (shadow j b v t) (overlay b v t) t.mem := by
  refine ⟨rfl,⟨rfl,rfl,?_⟩,?_⟩
  · intro p hp
    by_cases hit : b.exclusive p
    · exact overlay_in hit
    rw [overlay_out hit]
    exact (h.agree.memory p hp).trans (frame p hp hit).symm
  · intro p hp
    exact (overlay_out (fun x => j.separate p (sub.own p x) hp)).trans (h.shared p hp)

theorem Rel.flags (h : Rel j u v mem) (sub : RegionMap j b)
    (ok : ∀ p, j.area.protected p → Flags p mem t.mem) (p : Addr) :
    Flags p u.mem (shadow j b v t).mem := by
  by_cases hit : b.exclusive p
  · have own := sub.own p hit
    exact (Flags.same (h.owned p own)).trans ((ok p (.inr own)).trans (Flags.same (sub.inside hit)))
  · exact Flags.same (h.outside hit)

theorem Rel.code (h : Rel j u v mem) (sub : RegionMap j b) (active : Active c u) :
    Loaded (images c.base) (shadow j b v t).mem := by
  have prev := active.ready.code
  have stable (r : Piece) (i : Nat) (hi : i < byteLength ((images c.base).bytes r)) :
      (shadow j b v t).mem.cells ((images c.base).address r + BitVec.ofNat 64 i) =
      u.mem.cells ((images c.base).address r + BitVec.ofNat 64 i) := by
    apply h.outside
    exact fun hit => j.separate _ (sub.own _ hit) (.inr (j.held _ ⟨r,i,Nat.lt_of_lt_of_le hi (Nat.le_add_right _ 2),rfl⟩))
  refine ⟨fun r i hi => (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _
    (stable r i hi))).trans (prev.bytes r i hi),?_⟩
  intro r i hi
  simpa only [Arm64.Memory.perm,stable r i hi] using prev.readOnly r i hi

theorem Rel.active (h : Rel j u v mem) (sub : RegionMap j b) (a : Active c u)
    (ok : ∀ p, j.area.protected p → Flags p mem t.mem)
    (g : Preserved c.req c.frame u.mem (shadow j b v t).mem) : Active c (shadow j b v t) :=
  ⟨a.ready.transport (fun p => (h.flags sub ok p).perm) (fun p => (h.flags sub ok p).read)
    (h.code sub a) g.frame,fun p hp => (g.saved p hp).trans (a.saved p hp)⟩

theorem Reached.next (r : Reached j es u v m mem) (sub : RegionMap j b)
    (frame : ∀ p, j.area.protected p → ¬b.exclusive p → t.mem.cells p = mem.cells p)
    (path : History j (es ++ fs) n t) (ok : Allowed j fs)
    (state : StateAgrees n t) (sys : SystemRegistersAgree m n)
    (gp : t.reg 3#5 = u.reg 3#5) (tp : t.reg 4#5 = u.reg 4#5) :
    Progress j (es ++ fs) (shadow j b v t) := by
  refine ⟨_,n,t.mem,path,r.allowed.append ok,r.held.after sub frame,state,r.system.trans sys,?_⟩
  intro i hi
  have prev := r.platform i hi
  rcases hi with rfl | rfl
  · exact gp.trans prev
  · exact tp.trans prev

#print axioms Reached.next

end Crypto.Kzg.ProofImpl.RISCV64
