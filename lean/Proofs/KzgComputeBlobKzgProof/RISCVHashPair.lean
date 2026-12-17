import Proofs.KzgComputeBlobKzgProof.RISCVHashAdmission

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Addr} {s t u v : CPU} {size tick : Nat}

variable {c : Invocation rom base s size} {d : Invocation rom base t size}

variable {image : HashImage}
open Crypto.Baseline (CallAccess)

theorem Public.hash (same : Public s t size) (a : Hashing c u) (b : Hashing d v)
    (left : HashLoad image c) (right : HashLoad image d) :
    Crypto.Kzg.Challenge.RISCV64.SamePublic (hashInput left a) (hashInput right b) :=
  ⟨a.args.pc.trans b.args.pc.symm,
   a.link.trans b.link.symm,
   a.args.stack.trans (same.stack_eq.trans b.args.stack.symm),
   a.args.digest.trans ((congrArg (·.scalar.base) same.areas).trans b.args.digest.symm),
   a.args.input.trans ((congrArg (·.input.base) same.areas).trans b.args.input.symm),
   a.args.key.trans ((congrArg (·.encoded.base) same.areas).trans b.args.key.symm),
   a.args.work.trans ((congrArg (·.transcript.base) same.areas).trans b.args.work.symm)⟩

open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem full_window (r : Region) (valid : r.Valid) (pos : 0 < r.bytes)
    (inside : ∀ p, r.Contains p → RAMWindow p 1) : RAMWindow r.base r.bytes := by
  have initial := inside _ (caller_region_contains_offset r valid 0 pos)
  have last := inside _ (caller_region_contains_offset r valid (r.bytes-1) (by omega))
  simp only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] at initial
  refine ⟨initial.1,?_⟩
  have bound := last.2
  change r.base.toNat + r.bytes ≤ 2^64 at valid
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : r.bytes - 1 < 2^64),
    Nat.mod_eq_of_lt (by omega : r.base.toNat + (r.bytes - 1) < 2^64)] at bound
  omega

open Crypto.Kzg.Challenge.RISCV64 (sharedRegions exclusiveRegions)

private theorem positive (image : HashImage) (base : Addr) (u : CPU) :
    ∀ r ∈ sharedRegions image base u ++ exclusiveRegions u, 0 < r.bytes := by
  simp only [sharedRegions,exclusiveRegions,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  intro r h
  rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) | (rfl|rfl|rfl)
  all_goals exact Nat.zero_lt_succ _

theorem hash_placement (load : HashLoad image c) (a : Hashing c u) (env : Environment rom base s size) :
    Crypto.Kzg.Challenge.RISCV64.FullInvocation.Placement (hashInput load a) := by
  have placed := load.placed u a.call.fixed
  have route := a.args.delegate a.call load.covered
  refine ⟨?_,placed.hashExecutable,placed.digestExecutable⟩
  change ∀ r ∈ sharedRegions image (hashBase base) u ++ exclusiveRegions u, RAMWindow r.base r.bytes
  intro r mem
  refine full_window r (a.args.valid a.call load.covered r mem) (positive _ _ _ r mem) ?_
  intro p hit
  apply env.ram p
  apply route.protects p
  rcases List.mem_append.mp mem with h|h
  · exact .inl ⟨r,h,hit⟩
  · exact .inr ⟨r,h,hit⟩

#print axioms hash_placement
end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
