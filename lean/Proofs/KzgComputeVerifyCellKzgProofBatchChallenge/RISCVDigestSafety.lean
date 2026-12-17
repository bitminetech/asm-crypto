import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVDigestEvents
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 30000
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
open Crypto.RISCV64 (Access Width memoryEvent)
open Crypto.X25519.Invert.RISCV64 (observations DataGrants)

namespace DigestArgs

open Crypto.Baseline (CallAccess)

def trace (base sp : Address) (b : Buffers) (q : Request) :=
  events (base + BitVec.ofNat 64 Block.hashArgs.offset) sp b q

theorem input_safe (ready : b.Ready q) (off : Nat) (bound : off + 8 ≤ 56)
    (j : Nat) (lt : j < 8) :
    (ownership b stk fixed).protected (b.request.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  have req := ready.inside b.request (by simp)
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact .inr (.inr (.inl (req.2 _ (caller_region_contains_offset _ req.1 _
    (by change _ < 56;omega)))))

theorem safe (ctx : IndexMark.Context base b stk fixed s) (ready : b.Ready q) (sp : Address) :
    Allowed (ownership b stk fixed) (trace base sp b q) := by
  have len : 582 ≤ byteLength riscvInstructions + 2 := by decide +kernel
  have held := fun (n : Nat) (lt : n < 582) => ctx.held n (Nat.lt_of_lt_of_le lt len)
  obtain ⟨valid,_,sub⟩ := ready.slices (r := b.workHead q.m)
    (List.mem_append_left _ (by simp [Buffers.localReads]))
  intro e seen a ha
  simp only [trace,Block.offset,events,BitVec.add_assoc,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain rfl := List.mem_singleton.mp ha
    exact IndexMark.fetch held 316 2 (by decide)
  · obtain rfl := List.mem_singleton.mp ha
    exact IndexMark.fetch held 318 2 (by decide)
  · obtain rfl := List.mem_singleton.mp ha
    exact IndexMark.fetch held 320 4 (by decide)
  · obtain rfl := List.mem_singleton.mp ha
    exact IndexMark.fetch held 324 4 (by decide)
  · obtain rfl := List.mem_singleton.mp ha
    exact IndexMark.fetch held 328 4 (by decide)
  · obtain rfl := List.mem_singleton.mp ha
    exact IndexMark.fetch held 332 2 (by decide)
  · obtain rfl := List.mem_singleton.mp ha
    exact IndexMark.fetch held 334 4 (by decide)
  · rcases List.mem_cons.mp ha with rfl|tail
    · exact IndexMark.fetch held 338 4 (by decide)
    obtain rfl := List.mem_singleton.mp tail
    refine ⟨?_,fun _ h => h.elim,fun _ h => h.elim,fun _ h => h.elim⟩
    rintro p ⟨j,lt,rfl⟩
    simpa using input_safe (stk := stk) (fixed := fixed) ready 0 (by decide) j lt
  · rcases List.mem_cons.mp ha with rfl|tail
    · exact IndexMark.fetch held 342 4 (by decide)
    obtain rfl := List.mem_singleton.mp tail
    refine ⟨?_,fun _ h => h.elim,fun _ h => h.elim,fun _ h => h.elim⟩
    rintro p ⟨j,lt,rfl⟩
    exact input_safe ready 16 (by decide) j lt
  · obtain rfl := List.mem_singleton.mp ha
    exact IndexMark.fetch held 346 4 (by decide)
  · obtain rfl := List.mem_singleton.mp ha
    exact IndexMark.fetch held 350 4 (by decide)
  · obtain rfl := List.mem_singleton.mp ha
    exact IndexMark.fetch held 354 2 (by decide)
  · obtain rfl := List.mem_singleton.mp ha
    exact IndexMark.fetch held 356 4 (by decide)
  · obtain rfl := List.mem_singleton.mp ha
    exact IndexMark.fetch held 360 4 (by decide)
  · obtain rfl := List.mem_singleton.mp ha
    exact IndexMark.fetch held 364 2 (by decide)
  · obtain rfl := List.mem_singleton.mp ha
    exact IndexMark.fetch held 366 4 (by decide)
  · rcases List.mem_cons.mp ha with rfl|tail
    · exact IndexMark.fetch held 370 4 (by decide)
    obtain rfl := List.mem_singleton.mp tail
    refine ⟨fun _ h => h.elim,?_,fun _ h => h.elim,fun _ h => h.elim⟩
    rintro p ⟨j,lt,rfl⟩
    exact .inr (.inl (sub _ (caller_region_contains_offset _ valid j lt)))

theorem data (ctx : IndexMark.Context base b stk fixed s) (h : Working s b q q.m) :
    DataGrants Block.hashArgs.code s := by
  have place := h.dest
  have count := h.m
  have work := b.shifted_work q.m q.n
  rw [BitVec.add_assoc] at work
  obtain ⟨valid,align,sub⟩ := h.ready.slices (r := b.workHead q.m)
    (List.mem_append_left _ (by simp [Buffers.localReads]))
  rw [Block.code,hashArgs_bytes]
  have req := (h.ready.slices (r := b.request)
    (List.mem_append_left _ (by simp [Buffers.localReads]))).2.1
  have third : (b.request.base.toNat + 16) % 8 = 0 := by omega
  have g := grants ctx h.ready
  simp (config := {decide := true}) [DataGrants,hashArgsOps,Access.permitted,Width.bytes,
    Op.accesses,Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Crypto.X25519.Invert.RISCV64.scalar,Op.step,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,Instruction.step,
    reg_advance,pc_advance,reg_put,
    show s.reg 0#5 = 0 from reg_zero s,BitVec.add_assoc,place,count,work]
  exact ⟨⟨req,g.first⟩,⟨third,g.third⟩,align,g.write⟩

#print axioms safe
end DigestArgs
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
