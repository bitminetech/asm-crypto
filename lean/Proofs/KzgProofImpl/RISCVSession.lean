import Proofs.KzgProofImpl.RISCVScheduledFlags
import Proofs.KzgProofImpl.Agreement
import Proofs.KzgProofImpl.RISCVSailTransfer
import Proofs.KzgProofImpl.RISCVMiddle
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

abbrev Events := List (List Access)

def scope (c : Context) (rom : Addr → Prop) : BorrowScope where
  shared p := c.req.shared p ∨ rom p
  exclusive p := c.frame.area.Contains p ∨ c.req.writable p

structure Session (c : Context) where
  rom : Addr → Prop
  cpu : CPU
  machine : Machine
  board : ScalarBoard machine
  state : StateAgrees machine cpu
  seen : c.entry = restrictedCPU (scope c rom) cpu
  schedule : MemorySchedule (scope c rom).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ k u, EnvironmentAccess (scope c rom) (event k u)
  separate : ∀ p, (scope c rom).exclusive p → ¬(scope c rom).shared p
  ram : ∀ p, (scope c rom).protected p → RAMWindow p 1
  code : Loaded (images c.base) cpu.mem
  place : ∀ r : Piece, ChunkCodePlacement ((images c.base).bytes r) ((images c.base).address r) cpu.mem
  held : ∀ p, codeBytes c.entry p → rom p

abbrev Session.area (j : Session c) := scope c j.rom

variable {j : Session c} {k' : Session d} {b : BorrowScope}

def Allowed (j : Session c) (es : Events) :=
  ∀ e ∈ es, ∀ a ∈ e, CallAccess j.area (memoryEvent a)

structure RegionMap (j : Session c) (b : BorrowScope) : Prop where
  cover : ∀ p, b.protected p → j.area.protected p
  own : ∀ p, b.exclusive p → j.area.exclusive p

def RegionMap.shift (h : RegionMap j b) (k : Nat) : MemorySchedule b.protected where
  advance i v := j.schedule.advance (k + i) v
  preserves i v p hp := j.schedule.preserves (k + i) v p (h.cover p hp)

theorem RegionMap.permitted (h : RegionMap j b) (k i : Nat) (v : CPU) :
    EnvironmentAccess b (j.event (k + i) v) := by
  have a := j.permitted (k + i) v
  exact ⟨fun p hp => a.1 p (h.own p hp),fun p hp => a.2.1 p (h.cover p hp),
    fun p hp => a.2.2.1 p (h.cover p hp),fun p hp => a.2.2.2 p (h.cover p hp)⟩

theorem RegionMap.allowed (h : RegionMap j b)
    (ok : ∀ e ∈ es, ∀ a ∈ e, CallAccess b (memoryEvent a)) : Allowed j es := by
  intro e present i hi
  have a := ok e present i hi
  exact ⟨fun p hp => h.cover p (a.1 p hp),fun p hp => h.own p (a.2.1 p hp),a.2.2⟩

def LoadedROM (j : Session c) (mem : Arm64.Memory) :=
  ∀ p, j.rom p → mem.cells p = j.cpu.mem.cells p

theorem LoadedROM.site (h : LoadedROM j mem) (r : Piece) (i : Nat)
    (hi : i < byteLength ((images c.base).bytes r) + 2) :
    mem.cells ((images c.base).address r + BitVec.ofNat 64 i) =
    j.cpu.mem.cells ((images c.base).address r + BitVec.ofNat 64 i) :=
  h _ (j.held _ ⟨r,i,hi,rfl⟩)

theorem LoadedROM.code (h : LoadedROM j mem) : Loaded (images c.base) mem := by
  refine ⟨fun r i hi => (congrArg UInt8.ofBitVec (Crypto.ARM64.Imported.read8_of_cell _
    (h.site r i (by omega)))).trans (j.code.bytes r i hi),?_⟩
  intro r i hi
  simpa only [Arm64.Memory.perm,h.site r i (by omega)] using j.code.readOnly r i hi

theorem LoadedROM.place (h : LoadedROM j mem) (r : Piece) :
    ChunkCodePlacement ((images c.base).bytes r) ((images c.base).address r) mem :=
  ⟨(j.place r).window,(canExec_cells_eq _ _ _ _ (h.site r)).trans (j.place r).executable,(j.place r).packed⟩

structure Rel (j : Session c) (u v : CPU) (mem : Arm64.Memory) : Prop where
  seen : u = restrictedCPU j.area v
  agree : BorrowAgreement j.area.protected v {u with mem := mem}
  shared : ∀ p, j.area.shared p → v.mem.cells p = j.cpu.mem.cells p

theorem Rel.image (h : Rel j u v mem) : LoadedROM j v.mem :=
  fun p hp => h.shared p (.inr hp)

theorem Rel.cell (h : Rel j u v mem) (p) (hp : j.area.protected p) :
    (restrictMem j.area mem).cells p = u.mem.cells p := by
  rw [h.seen]
  have e : v.mem.cells p = mem.cells p := h.agree.memory p hp
  simp only [restrictedCPU,view_mem,restrictMem,e]

theorem Rel.data (h : Rel j u v mem) : Still c.req u.mem (restrictMem j.area mem) :=
  fun p hp => h.cell p (hp.elim (fun x => .inl (.inl x)) (fun x => .inr (.inr x)))

theorem Rel.actual (h : Rel j u v mem) : LoadedROM j mem :=
  fun p hp => (h.agree.memory p (.inl (.inr hp))).symm.trans (h.image p hp)

theorem Rel.owned (h : Rel j u v mem) (p) (hp : j.area.exclusive p) : mem.cells p = u.mem.cells p :=
  (owned_cells j.area {u with mem := mem} p hp).symm.trans (h.cell _ (.inr hp))

theorem Rel.read (h : Rel j u v mem) (p) (hp : j.area.protected p) :
    mem.canRead p 1 = u.mem.canRead p 1 := by
  have all (i : Nat) (hi : i < 1) : j.area.protected (p + BitVec.ofNat 64 i) := by
    obtain rfl : i = 0 := by omega
    simpa
  rw [← restricted_read (m := mem) all]
  simp only [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
    Arm64.Memory.perm,Arm64.Memory.isLazyFree,h.cell p hp]

theorem Rel.write (h : Rel j u v mem) (p) (hp : j.area.exclusive p) :
    mem.canWrite p 1 = u.mem.canWrite p 1 := by
  simp only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.perm,h.owned p hp]

end Crypto.Kzg.ProofImpl.RISCV64
