import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVItemEvents
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVSegment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.RISCV64.SailPort

namespace Iteration
variable {s t v u w z : CPU} {b : Buffers} {q : Request} {base : Address}
    {fixed : Region → Prop} {j : Iteration} {i : Fin (j.size q)}
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {stk : Region} {k : Nat}
open Crypto.RISCV64 (Access Width memoryEvent)
open Crypto.X25519.Invert.RISCV64 (observations DataGrants)

open Crypto.Baseline (CallAccess)

theorem slot_store (ready : b.Ready q) (i : Fin q.m) :
    CallAccess (ownership b stk fixed) (memoryEvent (.write (b.slot q.m i.val).base .double)) := by
  refine ⟨fun _ h => h.elim,?_,fun _ h => h.elim,fun _ h => h.elim⟩
  rintro p ⟨j,lt,rfl⟩
  exact .inr (.inl (inside_slot ready i _
    (caller_region_contains_offset _ (ready.slot i).1 j lt)))

theorem slot_aligned (ready : b.Ready q) (i : Fin q.m) :
    (b.slot q.m i.val).base.toNat % 8 = 0 := by
  have := ready.scratchAligned
  simp only [Buffers.slot,Buffers.table,Crypto.HMACSHA256.regionSlice,
    BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem args_safe (ctx : IndexMark.Context base b stk fixed u)
    (ready : b.Ready q) (lt : k < j.phase.count q) (pos : Located base (itemBlock j.phase) s) :
    Allowed (ownership b stk fixed) (j.argumentsTrace s.pc (s.reg 2#5) b q k) := by
  unfold Located at pos
  rw [pos]
  have len : 582 ≤ Crypto.Keccak256.byteLength riscvInstructions + 2 := by decide +kernel
  have held := fun (n : Nat) (lt : n < 582) => ctx.held n (Nat.lt_of_lt_of_le lt len)
  intro e seen a ha
  cases j <;> simp only [phase,itemBlock,Block.offset,argumentsTrace,BitVec.add_assoc,
    List.mem_cons,List.not_mem_nil,or_false] at seen
  · rcases seen with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · obtain rfl := List.mem_singleton.mp ha
      exact IndexMark.fetch held 170 4 (by decide)
    · obtain rfl := List.mem_singleton.mp ha
      exact IndexMark.fetch held 174 4 (by decide)
    · obtain rfl := List.mem_singleton.mp ha
      exact IndexMark.fetch held 178 2 (by decide)
    · obtain rfl := List.mem_singleton.mp ha
      exact IndexMark.fetch held 180 4 (by decide)
    · obtain rfl := List.mem_singleton.mp ha
      exact IndexMark.fetch held 184 2 (by decide)
    · obtain rfl := List.mem_singleton.mp ha
      exact IndexMark.fetch held 186 4 (by decide)
    · obtain rfl := List.mem_singleton.mp ha
      exact IndexMark.fetch held 190 2 (by decide)
    · obtain rfl := List.mem_singleton.mp ha
      exact IndexMark.fetch held 192 2 (by decide)
    · rcases List.mem_cons.mp ha with rfl|h
      · exact IndexMark.fetch held 194 4 (by decide)
      obtain rfl := List.mem_singleton.mp h
      exact slot_store ready ⟨k,lt⟩
    · obtain rfl := List.mem_singleton.mp ha
      exact IndexMark.fetch held 198 4 (by decide)
  · rcases seen with rfl|rfl|rfl|rfl
    · obtain rfl := List.mem_singleton.mp ha
      exact IndexMark.fetch held 256 4 (by decide)
    · obtain rfl := List.mem_singleton.mp ha
      exact IndexMark.fetch held 260 4 (by decide)
    · obtain rfl := List.mem_singleton.mp ha
      exact IndexMark.fetch held 264 2 (by decide)
    · obtain rfl := List.mem_singleton.mp ha
      exact IndexMark.fetch held 266 4 (by decide)
  · rcases seen with rfl|rfl|rfl|rfl|rfl
    · obtain rfl := List.mem_singleton.mp ha
      exact IndexMark.fetch held 288 4 (by decide)
    · obtain rfl := List.mem_singleton.mp ha
      exact IndexMark.fetch held 292 4 (by decide)
    · obtain rfl := List.mem_singleton.mp ha
      exact IndexMark.fetch held 296 2 (by decide)
    · obtain rfl := List.mem_singleton.mp ha
      exact IndexMark.fetch held 298 4 (by decide)
    · obtain rfl := List.mem_singleton.mp ha
      exact IndexMark.fetch held 302 4 (by decide)

theorem args_grants (ctx : IndexMark.Context base b stk fixed u)
    (a : Compared u s b q j.phase k) (lt : k < j.phase.count q) :
    DataGrants (itemBlock j.phase).code s := by
  cases j with
  | commit =>
    rw [phase,itemBlock,Block.code,commitArgs_bytes]
    let i : Fin q.m := ⟨k,lt⟩
    have ready := a.head.data.ready
    have place := a.head.data.dest
    have cur : s.reg 26#5 = BitVec.ofNat 64 k := a.head.position
    have aligned := slot_aligned ready i
    have ok := ready.slot_writable i u.mem (fun p hit => ctx.rights.write p (.inr (.inl hit)))
    rw [← a.stable.memory] at ok
    simp (config := {decide := true}) [DataGrants,commitArgsOps,Access.permitted,Width.bytes,
      Crypto.X25519.Invert.RISCV64.scalar,Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.scalar,Crypto.RISCV64.Op.accesses,Op.step,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,reg_advance,pc_advance,reg_put,
      show s.reg 0#5 = 0 from reg_zero s,BitVec.add_assoc,cur,place,b.reverse_slot q.m k]
    exact ⟨aligned,ok⟩
  | proof =>
    rw [phase,itemBlock,Block.code,proofArgs_bytes]
    exact ⟨rfl,rfl,rfl,rfl,trivial⟩
  | cell =>
    rw [phase,itemBlock,Block.code,parseArgs_bytes]
    exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

#print axioms args_safe
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
