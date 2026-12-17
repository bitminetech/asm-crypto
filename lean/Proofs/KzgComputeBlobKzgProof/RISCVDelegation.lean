import Proofs.KzgComputeBlobKzgProof.RISCVMap
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop} {base : Addr} {s u : CPU} {n : Nat}

def localStack (s : CPU) := s.reg 2#5 - 112#64
def localFrame (s : CPU) := stackRegion (s.reg 2#5) 112

structure Parent (s : CPU) (n : Nat) : Prop where
  enough : 2992 ≤ (s.reg 2#5).toNat
  ready : (buffers s n).Ready

theorem Parent.local_inside (h : Parent s n) :
    ∀ p, (localFrame s).Contains p → (frame s).Contains p := by
  have q := stack_child (used := 0) (depth := 112) h.enough (by decide)
  simpa [localFrame,frame] using q

structure ParseArgs (base : Addr) (s u : CPU) (n : Nat) : Prop where
  pc : u.pc = parseBase base
  stack : u.reg 2#5 = localStack s
  input : u.reg 10#5 = (buffers s n).input.base
  count : u.reg 11#5 = countAddress base
  poly : u.reg 12#5 = (buffers s n).poly.base

namespace ParseArgs
variable (args : ParseArgs base s u n)
include args

theorem inside (h : Parent s n) :
    ∀ p, (Crypto.Kzg.BlobToPoly.RISCV64.stackArea u).Contains p → (frame s).Contains p := by
  change ∀ p, (stackRegion (u.reg 2#5) 336).Contains p → _
  rw [args.stack]
  exact stack_child (used := 112) h.enough (by decide)

theorem separate (h : Parent s n) :
    (Crypto.Kzg.BlobToPoly.RISCV64.stackArea u).Disjoint (localFrame s) := by
  change (stackRegion (u.reg 2#5) 336).Disjoint _
  rw [args.stack]
  exact stack_separate (used := 112) h.enough (by decide)

theorem input_area : Crypto.Kzg.BlobToPoly.RISCV64.inputArea u 4096 = (buffers s n).input := by
  unfold Crypto.Kzg.BlobToPoly.RISCV64.inputArea
  rw [args.input]
  all_goals rfl

theorem count_area : Crypto.Kzg.BlobToPoly.RISCV64.countArea u = countArea base := by
  unfold Crypto.Kzg.BlobToPoly.RISCV64.countArea
  rw [args.count]
  all_goals rfl

theorem output_area : Crypto.Kzg.BlobToPoly.RISCV64.outputArea u 4096 = (buffers s n).poly := by
  unfold Crypto.Kzg.BlobToPoly.RISCV64.outputArea
  rw [args.poly]
  all_goals rfl

theorem delegate (h : Parent s n) :
    Delegated (scope rom base s n) (Crypto.Kzg.BlobToPoly.RISCV64.scope (parseBase base) u 4096) := by
  constructor
  · intro p shared
    rcases shared with ⟨i,code⟩ | pool | radix | input | count
    · exact .inl (.inr (.inr (.inr ⟨Crypto.Kzg.BlobToPoly.RISCV64.imageArea (parseBase base) i,(.inr (.inr (.inl ⟨i,rfl⟩))),code⟩)))
    · exact .inl (.inr (.inr (.inr ⟨Crypto.Kzg.BlobToPoly.RISCV64.poolArea (parseBase base),(.inr (.inr (.inr (.inl rfl)))),pool⟩)))
    · exact .inl (.inr (.inr (.inr ⟨Crypto.Kzg.BlobToPoly.RISCV64.radixArea (parseBase base),(.inr (.inr (.inr (.inr (.inl rfl))))),radix⟩)))
    · exact .inl (.inl (args.input_area ▸ input : (buffers s n).input.Contains p))
    · rw [args.count_area] at count
      exact .inl (.inr (.inr (.inr ⟨countArea base,(.inr (.inl rfl)),count⟩)))
  · intro p owned
    rcases owned with st | poly
    · exact .inl (args.inside h p st)
    · rw [args.output_area] at poly
      exact .inr (.inl (h.ready.poly_inside p poly))

end ParseArgs


end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
