import Proofs.SHA512Blocks.RISCV64Functional
import Proofs.ARM64.ImportedCallerEntry

namespace Crypto.SHA512Blocks.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.Reference.SHA512Block (roundConstant)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.ARM64.Imported (address_reconstruct caller_region_contains_offset)

def addresses (s : CPU) : Addresses := ⟨s.reg 10#5, s.reg 11#5, s.reg 12#5⟩
def frame (s : CPU) : Region := ⟨localBase s, 752⟩
def code (s : CPU) : Region := ⟨s.pc, 1540⟩
def constants (s : CPU) : Region := ⟨s.pc + 1544#64, 640⟩
def link (s : CPU) : Region := ⟨s.reg 1#5, 0⟩

private theorem outsideRegion {r : Region} {p : Addr} (valid : r.Valid) (outside : ¬ r.Contains p) :
    r.bytes ≤ (p - r.base).toNat := by
  by_contra! within
  let delta := (p - r.base).toNat
  have located := caller_region_contains_offset r valid delta within
  rw [address_reconstruct] at located
  exact outside located

theorem operands_fromEntry {s : CPU} {args : Arguments}
    (entry : EntryMemory (addresses s) args.count (frame s) (code s) (constants s) (link s))
    (encoded : Encoded s.mem.read8 (addresses s) args)
    (table : ∀ i : Fin 80, s.mem.read64 ((constants s).base + wordOffset i.val) = roundConstant i) :
    Operands s args := by
  let a := addresses s
  let borrow := scope a args.count (frame s) (code s) (constants s) (link s)
  have keep {p : Addr} (inside : borrow.shared p) : ¬ (a.hashRegion.Contains p ∨ (frame s).Contains p) :=
    entry.immutable p inside
  have tableAt (j : Nat) (bound : j < 640) :
      borrow.shared (s.pc + 1544#64 + BitVec.ofNat 64 j) :=
    Or.inr (Or.inr (Or.inr (Or.inl (caller_region_contains_offset _ entry.constantsValid j bound))))
  have dataAt (j : Nat) (bound : j < 128 * args.count.toNat) :
      borrow.shared (s.reg 11#5 + BitVec.ofNat 64 j) :=
    Or.inl (caller_region_contains_offset _ entry.dataValid j bound)
  refine ⟨?_, ?_, ?_, table, ?_, ?_, ?_, count_read64 _ _ _ encoded.2.2, encoded.1, encoded.2.1⟩
  · intro j within
    apply outsideRegion entry.frameValid
    intro clash
    exact entry.hashStack _ ⟨caller_region_contains_offset _ entry.hashValid j within, clash⟩
  · intro j within
    exact outsideRegion entry.frameValid (fun h => keep (tableAt j within) (Or.inr h))
  · intro j within
    exact outsideRegion entry.hashValid (fun h => keep (tableAt j within) (Or.inl h))
  · intro j within
    exact outsideRegion entry.frameValid (fun h => keep (dataAt j within) (Or.inr h))
  · intro j within
    exact outsideRegion entry.hashValid (fun h => keep (dataAt j within) (Or.inl h))
  · intro j within
    have immutable : borrow.shared (s.reg 12#5 + BitVec.ofNat 64 j) :=
      Or.inr (Or.inl (caller_region_contains_offset _ entry.countValid j within))
    exact outsideRegion entry.frameValid (fun h => keep immutable (Or.inr h))

end Crypto.SHA512Blocks.RISCV64
