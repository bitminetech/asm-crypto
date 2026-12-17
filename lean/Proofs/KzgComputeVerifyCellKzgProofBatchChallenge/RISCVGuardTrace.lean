import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVCompleted
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 6500000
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

open Crypto.X25519.Invert.RISCV64 (observations DataGrants)
open Crypto.Kzg.FrInverse.RISCV64 (restored_frame_observations)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.RISCV64 (Access memoryEvent)

variable {base : Address} {s u v w : CPU} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

variable {x y z t : Point} {site : ReturnSite}

open Crypto.Kzg.FrInverse.RISCV64 (frame frame_effect entered_frame_observations)

namespace GuardTrace

private theorem join (l h : List Op) (s : CPU) :
    observations (l ++ h) s = observations l s ++ observations h (run l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons i more ih =>
    simp only [List.cons_append,observations,ih,run]

private theorem tail_same (a : Arguments s b q) (c : Arguments u b q)
    (pos : s.pc = u.pc)
    : observations (capture ++ (enter.drop 24 ++ capacity)) s = observations (capture ++ (enter.drop 24 ++ capacity)) u := by
  rw [enter_bytes,capacity_bytes]
  simp (config := {decide := true}) [observations,Crypto.X25519.Invert.RISCV64.scalar,Op.accesses,Crypto.AES128CTR.RISCV64.Op.accesses,
      Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.scalar,
      Crypto.RISCV64.Op.accesses,Op.step,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,reg_advance,pc_advance,reg_put,
      BitVec.add_assoc,show s.reg 0#5 = 0#64 from reg_zero s,show u.reg 0#5 = 0#64 from reg_zero u,
      capture,enterOps,capacityOps,a.commitments,a.commitmentIndices,a.dest,c.commitments,c.commitmentIndices,c.dest,pos]

theorem trace_same (a : EntryData s b q fixed) (c : EntryData u b q fixed)
    (pos : s.pc = u.pc) (level : s.reg 2#5 = u.reg 2#5) :
    Block.entry.trace s = Block.entry.trace u := by
  rw [Block.trace,Block.trace,Block.code,entry_split,join _ _ s,join _ _ u]
  refine congrArg₂ (· ++ ·) ?_ ?_

  · rw [(entered_frame_observations s).1,(entered_frame_observations u).1,pos,level]
  · rw [frame_effect,frame_effect]
    exact tail_same a.arguments c.arguments (congrArg (· + 28#64) pos)

#print axioms trace_same
end GuardTrace
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
