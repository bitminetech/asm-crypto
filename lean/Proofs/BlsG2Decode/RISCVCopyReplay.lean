import Proofs.BlsG2Decode.RISCVCopy
import Proofs.AES128CTR.RISCV64PublicFragment
import Proofs.AES128CTR.RISCV64OperandGrants
import Proofs.BlsG2Uncompress.RISCVCallerMemory

set_option maxRecDepth 20000
set_option maxHeartbeats 4700000

namespace Crypto.BlsG2Decode.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Access Reg reg_put reg_advance)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded public_fragment
  FixedOperands checkFixedOperands DataOperand)
open Crypto.Poly1305.RISCV64 (CodeGrants PublicFlow)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded fragment_replay)
open Crypto.BlsG2Decode.Image (riscvInstructions)
open Crypto.BlsG1Uncompress.RISCV64 (insn)
open Crypto.BlsG2Uncompress.RISCV64 (read_region write_region)
open Crypto.BlsFp12Conjugate (copiedRegion copied_outside prefix_valid prefix_subset)
open Crypto.ARM64.Imported (read8_of_cell canRead_cells_eq canWrite_cells_eq canExec_cells_eq caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

private def memoryOps : List Op := copyCycle.take 2

theorem cycle_grants (s : CPU)
    (src : (Access.read (s.reg 29#5) .double).permitted s.mem = true)
    (dst : (Access.write (s.reg 30#5) .double).permitted s.mem = true) :
    DataGrants copyCycle s := by
  change DataGrants (memoryOps ++ copyCycle.drop 2) s
  apply (Crypto.AES128CTR.RISCV64.data_grants_append _ _ _).mpr
  refine ⟨?_, DataGrants.no_memory _ _ (by decide +kernel)⟩
  apply DataGrants.of_fixed_operands memoryOps s [29#5,30#5] (FixedOperands.of_check (by decide +kernel))
  intro op present arg exactOp
  rw [show memoryOps = [insn (.load .double 28 29 0) 4, insn (.store .double 28 30 0) 4] from rfl] at present
  simp only [List.mem_cons,List.not_mem_nil,or_false] at present
  rcases present with rfl | rfl
  · change some ⟨false,29#5,0#64,.double⟩ = some arg at exactOp
    obtain rfl := Option.some.inj exactOp
    simpa only [DataOperand.access, Bool.false_eq_true, if_false, BitVec.add_zero] using src
  · change some ⟨true,30#5,0#64,.double⟩ = some arg at exactOp
    obtain rfl := Option.some.inj exactOp
    simpa only [DataOperand.access, if_true, BitVec.add_zero] using dst

def copyTrace (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n + 1 => copyTrace s n ++ observations copyCycle (copyLoop s n)

theorem copy_trace_length (s : CPU) (n : Nat) : (copyTrace s n).length = 6*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copyTrace, List.length_append, ih, Crypto.AES128CTR.RISCV64.observations_length, Nat.mul_succ]
    rfl

private theorem copy_cycle_public {s t : CPU}
    (pc : s.pc = t.pc) (src : s.reg 29#5 = t.reg 29#5) (dst : s.reg 30#5 = t.reg 30#5) (count : s.reg 7#5 = t.reg 7#5) :
    observations copyCycle s = observations copyCycle t := by
  have same : PublicFlow [29#5,30#5,7#5,0#5] s t := ⟨pc, fun r h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact src
    · exact dst
    · exact count
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm⟩
  exact (public_fragment (ops := copyCycle) (selected := []) (by decide +kernel) same).1

theorem copy_trace_public {s t : CPU}
    (lc : s.reg 7 = 36#64) (rc : t.reg 7 = 36#64)
    (srcS : (copiedRegion (s.reg 29) 36).Valid) (dstS : (copiedRegion (s.reg 30) 36).Valid)
    (sepS : (copiedRegion (s.reg 30) 36).Disjoint (copiedRegion (s.reg 29) 36))
    (srcT : (copiedRegion (t.reg 29) 36).Valid) (dstT : (copiedRegion (t.reg 30) 36).Valid)
    (sepT : (copiedRegion (t.reg 30) 36).Disjoint (copiedRegion (t.reg 29) 36))
    (pc : s.pc = t.pc) (src : s.reg 29#5 = t.reg 29#5) (dst : s.reg 30#5 = t.reg 30#5)
    {n : Nat} (fits : n ≤ 36) :
    copyTrace s n = copyTrace t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a := copy_loop s lc srcS dstS sepS n (by omega)
    have b := copy_loop t rc srcT dstT sepT n (by omega)
    rw [copyTrace, copyTrace, ih (by omega),
      copy_cycle_public (by rw [a.pc,b.pc,pc])
        (a.source.trans ((congrArg (· + BitVec.ofNat 64 (8*n)) src).trans b.source.symm))
        (a.destination.trans ((congrArg (· + BitVec.ofNat 64 (8*n)) dst).trans b.destination.symm))
        (a.count.trans b.count.symm)]

theorem append_replay {base : Addr} {s t u : CPU} {a b : List (List Access)}
    (left : Replay riscvInstructions base s a t) (right : Replay riscvInstructions base t b u) :
    Replay riscvInstructions base s (a ++ b) u := by
  induction left with
  | nil => exact right
  | step fetched grants _ ih => exact .step fetched grants (ih right)

theorem copy_replay {base : Addr} {s : CPU}
    (pc : s.pc = base + 62#64) (count : s.reg 7 = 36#64)
    (image : Loaded riscvInstructions base s.mem) (code : CodeGrants riscvInstructions base s)
    (extent : (⟨base, byteLength riscvInstructions⟩ : Region).Valid)
    (src : (copiedRegion (s.reg 29) 36).Valid) (dst : (copiedRegion (s.reg 30) 36).Valid)
    (apart : (copiedRegion (s.reg 30) 36).Disjoint (copiedRegion (s.reg 29) 36))
    (codeApart : (copiedRegion (s.reg 30) 36).Disjoint ⟨base,byteLength riscvInstructions⟩)
    (read : ∀ p, (copiedRegion (s.reg 29) 36).Contains p → s.mem.canRead p 1 = true)
    (write : ∀ p, (copiedRegion (s.reg 30) 36).Contains p → s.mem.canWrite p 1 = true)
    (srcAlign : (s.reg 29).toNat % 8 = 0) (dstAlign : (s.reg 30).toNat % 8 = 0)
    {n : Nat} (fits : n ≤ 36) :
    Replay riscvInstructions base s (copyTrace s n) (copyLoop s n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    let before := copyLoop s n
    have facts := copy_loop s count src dst apart n (by omega)
    have same p (out : ¬(copiedRegion (s.reg 30) 36).Contains p) : before.mem.cells p = s.mem.cells p := by
      rw [show before.mem = _ from facts.memory]
      exact copied_outside _ _ _ n (prefix_valid (by omega) dst) p
        (fun hit => out (prefix_subset (by omega : n ≤ 36) hit))
    have codeCell j (h : j < byteLength riscvInstructions) :
        before.mem.cells (base + BitVec.ofNat 64 j) = s.mem.cells (base + BitVec.ofNat 64 j) := by
      apply same
      intro inside
      exact codeApart _ ⟨inside,caller_region_contains_offset _ extent j h⟩
    have loaded : Loaded riscvInstructions base before.mem := fun j h =>
      (congrArg UInt8.ofBitVec (read8_of_cell _ (codeCell j h))).trans (image j h)
    have exec : CodeGrants riscvInstructions base before := ⟨code.align,
      (canExec_cells_eq before.mem s.mem _ _ codeCell).trans code.executable⟩
    have srcPermit p (hit : (copiedRegion (s.reg 29) 36).Contains p) :
        before.mem.canRead p 1 = true := by
      rw [canRead_cells_eq before.mem s.mem p 1 (by
        intro j hj
        have zero : j = 0 := by omega
        subst j
        simp only [BitVec.add_zero]
        exact same p (fun other => apart p ⟨other, hit⟩))]
      exact read p hit
    have targetPerm p (hit : (copiedRegion (s.reg 30) 36).Contains p) :
        before.mem.canWrite p 1 = true := by
      rw [show before.mem = _ from facts.memory]
      unfold Crypto.BlsFp12Conjugate.copyWords
      rw [Crypto.HMACSHA256.ARM64.writeWords_canWrite]
      exact write p hit
    have ready : before.pc = base + 62#64 := by
      rw [show before.pc = _ from facts.pc, if_neg (show n ≠ 36 by omega), pc]
    have grants := cycle_grants before (facts.source ▸ read_region _ _ src srcPermit .double (8*n)
      (by change 8*n+8 ≤ 288; omega) srcAlign (by change (8*n) % 8 = 0; omega))
      (facts.destination ▸ write_region _ _ dst targetPerm .double (8*n)
        (by change 8*n+8 ≤ 288; omega) dstAlign (by change (8*n) % 8 = 0; omega))
    exact append_replay (ih (by omega)) (fragment_replay copy_fragments.2 ready loaded exec grants)

#print axioms cycle_grants
#print axioms copy_trace_length
#print axioms copy_trace_public
#print axioms append_replay
#print axioms copy_replay

end Crypto.BlsG2Decode.RISCV64
