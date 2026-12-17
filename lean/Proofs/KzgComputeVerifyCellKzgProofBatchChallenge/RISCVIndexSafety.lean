import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVIndexHistory
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVDigestAdmission
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority CallAccess)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read)
namespace IndexMark

variable {b : Buffers} {q : Request} {base : Address} {stk : Region} {fixed : Region → Prop}

theorem protected_item (v : b.Valid q) (i : Fin q.n) (p : Address)
    (hit : (b.commitmentIndices.item 8 i.val).Contains p) :
    (ownership b stk fixed).protected p :=
  .inl (.inl ⟨_,by simp [Buffers.shared],v.commitmentIndices.item_inside i.isLt p hit⟩)

theorem readable (v : b.Valid q) {s : CPU} (rights : AccessRights b stk fixed s)
    (i : Fin q.n) : s.mem.canRead (b.commitmentIndices.item 8 i.val).base 8 = true := by
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
    caller_region_read _ _ (v.commitmentIndices.validItem i.isLt)
      (fun p hit => rights.read p (protected_item v i p hit)) 0 8 (by change 8 ≤ 8;decide)

open Crypto.RISCV64 (Access memoryEvent)
open Crypto.X25519.Invert.RISCV64 (DataGrants)

theorem grants {s : CPU} (rights : AccessRights b stk fixed s) (j : IndexMark q)
    (a : j.enabled b s) : DataGrants j.block.code s := by
  cases j with
  | test k =>
    rw [block,Block.code,indexExit_bytes]
    exact ⟨rfl,trivial⟩
  | back i =>
    rw [block,Block.code,indexNext_bytes,indexBack_bytes]
    exact ⟨rfl,rfl,trivial⟩
  | check i =>
    change AtHead s b q .index i.val at a
    have ptr := a.data.commitmentIndices
    have cur : s.reg 6#5 = BitVec.ofNat 64 i.val := a.position
    have address : (BitVec.ofNat 64 i.val <<< 3) + b.commitmentIndices.data =
        (b.commitmentIndices.item 8 i.val).base :=
      (BitVec.add_comm _ _).trans (b.commitmentIndices.shifted _ 3)
    have alignment := a.data.ready.commitmentIndices.alignedItem (by decide) i.isLt
    have ok := readable a.data.ready.toValid rights i
    rw [block,Block.code,readIndex_bytes,indexBad_bytes]
    simp (config := {decide := true}) [DataGrants,readIndexOps,indexBadOps,scalar,Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.scalar,Crypto.RISCV64.Op.accesses,Op.step,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,reg_advance,pc_advance,reg_put,
      Access.permitted,Crypto.RISCV64.Width.bytes,ptr,cur,address,alignment,ok]

variable (rom : ∀ j < 582, (ownership b stk fixed).protected (base + BitVec.ofNat 64 j))
include rom

theorem fetch (off n : Nat) (fits : off + n ≤ 582) :
    CallAccess (ownership b stk fixed) (memoryEvent (.fetch (base + BitVec.ofNat 64 off) n)) := by
  refine ⟨?_,fun _ h => h.elim,fun _ h => h.elim,fun _ h => h.elim⟩
  rintro p ⟨i,lt,rfl⟩
  change i < n at lt
  change (ownership b stk fixed).protected (base + BitVec.ofNat 64 off + BitVec.ofNat 64 i)
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact rom _ (by omega)

theorem within (v : b.Valid q) (sp : Address) (mark : IndexMark q) :
    Allowed (ownership b stk fixed) (publicEvents b base sp mark) := by
  intro e seen a ha
  cases mark <;> simp only [publicEvents,block,Block.offset,events,BitVec.add_assoc,List.mem_cons,
    List.not_mem_nil,or_false] at seen
  · subst e
    obtain rfl := List.mem_singleton.mp ha
    exact fetch rom 216 4 (by decide)
  · rename_i i
    rcases seen with rfl|rfl|rfl|rfl
    · obtain rfl := List.mem_singleton.mp ha
      exact fetch rom 220 4 (by decide)
    · obtain rfl := List.mem_singleton.mp ha
      exact fetch rom 224 2 (by decide)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl
      · exact fetch rom 226 4 (by decide)
      · refine ⟨?_,fun _ h => h.elim,fun _ h => h.elim,fun _ h => h.elim⟩
        rintro p ⟨j,lt,rfl⟩
        exact protected_item v i _
          (caller_region_contains_offset _ (v.commitmentIndices.validItem i.isLt) j lt)
    · obtain rfl := List.mem_singleton.mp ha
      exact fetch rom 230 4 (by decide)
  · rcases seen with rfl|rfl
    · obtain rfl := List.mem_singleton.mp ha
      exact fetch rom 234 2 (by decide)
    · obtain rfl := List.mem_singleton.mp ha
      exact fetch rom 236 2 (by decide)

#print axioms within
end IndexMark
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
