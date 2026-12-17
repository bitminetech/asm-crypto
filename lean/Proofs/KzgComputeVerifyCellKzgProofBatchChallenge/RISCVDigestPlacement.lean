import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVDigestConnect
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

open private full_window from Proofs.KzgComputeChallenge.RISCVHashPair
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64 (MemorySchedule)
open Crypto.RISCV64.SailPort

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.KzgValidateG1.RISCV64 (Event)

variable {base : Address} {s u v w : CPU} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}

open Crypto.Kzg.CellChallenge.RISCV64
open Crypto.Kzg.CellChallenge.RISCV64.Qualified
open Crypto.HMACSHA256 (stackRegion_valid frame_base_end)
variable {image : Crypto.Kzg.CellChallenge.RISCV64.Image}

open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.Kzg.ComputeChallenge.RISCV64 (nested)
open Crypto.Kzg.CellChallenge (RequestLayout exclusive shared)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_exec)
open Crypto.RISCV64 (callerImage)

private theorem empty_window {p : Addr} {n k : Nat} (h : RAMWindow p n) (le : k ≤ n) :
    RAMWindow (p + BitVec.ofNat 64 k) 0 := by
  rcases h with ⟨lo,hi⟩
  unfold RAMWindow
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k < 2^64),
    Nat.mod_eq_of_lt (by omega : p.toNat + k < 2^64)]
  omega

private theorem list_end (r : Runtime base b q fixed) {a : ListBuffer} {size count : Nat}
    (member : a.region ∈ b.shared) (valid : a.Valid size count) :
    RAMWindow a.data 0 := by
  have pos : 0 < a.region.bytes := by have := valid.room; have := valid.header; omega
  have win := full_window a.region valid.extent pos (fun p hit =>
    r.ram p (.inl (.inl ⟨_,member,hit⟩)))
  exact empty_window win (by have := valid.room; omega : a.offset ≤ a.region.bytes)

private theorem empty_input (r : Runtime base b q fixed) (ready : b.Ready q)
    (j : Region) (hit : j ∈ (b.layout q.m n).shared) (empty : j.bytes = 0) :
    RAMWindow j.base 0 := by
  simp only [RequestLayout.shared,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hit
  rcases hit with (rfl|rfl|rfl|rfl|rfl|rfl)|⟨_,_,rfl⟩
  · contradiction
  · have room := ready.capacity
    unfold required at room
    have win := full_window b.scratch ready.scratch (by omega) (fun p inside =>
      r.ram p (.inr (.inr (.inl inside))))
    exact empty_window win (by omega : 2296 ≤ b.scratch.bytes)
  · exact list_end r (by simp [Buffers.shared]) ready.commitmentIndices
  · exact list_end r (by simp [Buffers.shared]) ready.cellIndices
  · exact list_end r (by simp [Buffers.shared]) ready.cells
  · exact list_end r (by simp [Buffers.shared]) ready.proofs
  · contradiction

private theorem nonempty_code (image : Crypto.Kzg.CellChallenge.RISCV64.Image)
    (p u : Address) (j : Region) (hit : j ∈ codeRegions image p u) : 0 < j.bytes := by
  simp only [codeRegions,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals exact Nat.zero_lt_succ _

private theorem placed {p : Addr} (c : Enough image p)
    (empty : ∀ j ∈ c.request.shared, j.bytes = 0 → RAMWindow j.base 0)
    (fetch : c.cpu.mem.canExec (shaBase image (p + 64#64)) (Crypto.RISCV64.codeEnd + 2) = true) :
    c.body.Placement := by
  constructor
  · intro j hit
    by_cases zero : j.bytes = 0
    · rw [zero]
      apply empty j _ zero
      rcases List.mem_append.mp hit with h|h
      · rcases List.mem_append.mp h with h|h
        · exact h
        · exact False.elim ((Nat.ne_of_gt (nonempty_code _ _ _ j h)) zero)
      · simp only [exclusive,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl|rfl
        all_goals exact False.elim ((Nat.ne_of_gt (Nat.zero_lt_succ _)) zero)
    refine full_window j (c.body.geometry.valid _ hit) (Nat.pos_of_ne_zero zero) ?_
    intro a inside
    apply c.ram
    rw [← HashEntry.guard_scope c]
    rcases List.mem_append.mp hit with h|h
    · exact .inl ⟨_,h,inside⟩
    · exact .inr ⟨_,h,inside⟩
  · change (guarded c.cpu).mem.canExec _ _ = true
    rw [(guard_ready c.cpu).memory]
    exact fetch

namespace DigestArgs.Sent
variable (a : Sent r entries tick x y v) (m : DigestImage r image)

theorem delegate :
    Delegated (ownership b (stack r.start) fixed) (a.ready m).scope := by
  rw [HashEntry.guard_scope]
  exact (a.admitted m).grants (a.nested_frame m)

private theorem code_at {p : Address} (c : Enough image p) :
    ∀ i < byteLength prefixBytes + 2, c.scope.protected (p + BitVec.ofNat 64 i) := by
  have pre : (⟨p,64⟩ : Region) ∈ codeRegions image (p + 64#64) (work c.cpu) := by
    simp [codeRegions,show p + 64#64 - 64#64 = p by bv_omega]
  have valid := c.geometry.valid _ (List.mem_append_left _ (List.mem_append_right _ pre))
  have fit : byteLength prefixBytes + 2 ≤ 64 := by decide +kernel
  rw [HashEntry.guard_scope]
  exact fun i hi => .inl ⟨_,List.mem_append_right _ pre,
    caller_region_contains_offset _ valid i (Nat.lt_of_lt_of_le hi fit)⟩

private theorem extra_fetch {p : Address} (c : Enough image p) (u : CPU)
    (seen : c.cpu = view c.scope u)
    (fetch : u.mem.canExec (shaBase image (p + 64#64)) (Crypto.RISCV64.codeEnd + 2) = true) :
    c.cpu.mem.canExec (shaBase image (p + 64#64)) (Crypto.RISCV64.codeEnd + 2) = true := by
  have pre : callerImage (shaBase image (p + 64#64)) ∈ codeRegions image (p + 64#64) (work c.cpu) := by
    simp [codeRegions]
  have fit : Crypto.RISCV64.codeEnd + 2 ≤ Crypto.RISCV64.image.size := by decide +kernel
  rw [seen, view_mem]
  refine (restricted_exec ?_).trans fetch
  rw [HashEntry.guard_scope]
  exact fun i hi => .inl ⟨_,List.mem_append_right _ pre,
    caller_region_contains_offset _ c.hash.valid i (Nat.lt_of_lt_of_le hi fit)⟩

noncomputable def ambient (k : Nat) :
    EntryContext (a.ready m) (ownership b (stack r.start) fixed) := by
  have seen : (a.ready m).cpu = view (a.ready m).scope y.cpu := by
    rw [HashEntry.guard_scope]; rfl
  have fetch := extra_fetch (a.ready m) y.cpu seen (m.fetchSha _ a.incoming.carried.image)
  exact ⟨a.delegate m,y.cpu,seen,nested r.env k ⟨fun _ h => .inl h,fun _ h => h⟩,
    y.machine,a.incoming.board,a.incoming.agrees,code_at _,(a.admitted m).code,(a.admitted m).placement,
    placed _ (empty_input r a.pending.input.ready (n := entries.size)) fetch,r.ram⟩

#print axioms delegate
#print axioms ambient
end DigestArgs.Sent
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
