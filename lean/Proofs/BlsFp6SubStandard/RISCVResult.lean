import Proofs.BlsFp6SubStandard.RISCVSerial
import Proofs.BlsFp6SubStandard.EthLibAdapter

namespace Crypto.BlsFp6SubStandard.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp6Sub (Coefficients)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFp2SubStandard.RISCV64 (entered returned SerialResult serial_words differenceLane)
open Crypto.HMACSHA256 (regionSlices_disjoint regionSlice_inside)

set_option maxRecDepth 16000
set_option maxHeartbeats 3500000

def coefficients (s : CPU) (r : Region) : Coefficients :=
  ⟨⟨readLimbs s.mem (coefficient r 0 false).base, readLimbs s.mem (coefficient r 0 true).base⟩,
    ⟨readLimbs s.mem (coefficient r 1 false).base, readLimbs s.mem (coefficient r 1 true).base⟩,
    ⟨readLimbs s.mem (coefficient r 2 false).base, readLimbs s.mem (coefficient r 2 true).base⟩⟩

def sum (s : CPU) (i : Fin 3) (hi : Bool) :=
  Crypto.BlsFpSub.subtractResidues (readLimbs s.mem (coefficient (left s) i hi).base)
    (readLimbs s.mem (coefficient (right s) i hi).base)

theorem child_words {s t : CPU} {i : Fin 3} (ready : Ready s i t)
    (data : Inputs s t) (result : SerialResult t (native t))
    (leftValid : (left s).Valid) (rightValid : (right s).Valid) (hi : Bool) :
    readLimbs (native t).mem (coefficient (destination s) i hi).base = sum s i hi := by
  have answer := serial_words t hi
  rw [ready.out] at answer
  rw [result.mem]
  unfold coefficient
  rw [answer]
  unfold differenceLane sum coefficient
  rw [ready.a, ready.b]
  have same (r : Region) (valid : r.Valid) (len : r.bytes = 288)
      (held : ∀ p, r.Contains p → t.mem.cells p = s.mem.cells p) :
      readLimbs t.mem (Crypto.BlsFp2SubStandard.RISCV64.lane (lane r i) hi).base =
        readLimbs s.mem (Crypto.BlsFp2SubStandard.RISCV64.lane (lane r i) hi).base := by
    apply read_words_same _ _ _ rfl
      (Crypto.BlsFp2SubStandard.RISCV64.lane_valid rfl (lane_valid len valid i) hi)
    intro p hit
    exact held p (lane_inside len valid i
      (Crypto.BlsFp2SubStandard.RISCV64.lane_inside rfl (lane_valid len valid i) hi hit))
  rw [same _ leftValid rfl data.left, same _ rightValid rfl data.right]

theorem disjoint_lanes {r : Region} (valid : r.Valid) (length : r.bytes = 288)
    {i j : Fin 3} (different : i ≠ j) : (lane r i).Disjoint (lane r j) := by
  have ne : i.val ≠ j.val := fun eq => different (Fin.ext eq)
  have fits (k : Fin 3) : offset k + 96 ≤ r.bytes := length.symm ▸ lane_fits k
  have order : offset i + 96 ≤ offset j ∨ offset j + 96 ≤ offset i := by unfold offset; omega
  intro p both
  exact order.elim (fun a => regionSlices_disjoint r _ _ _ _ valid a (fits j) p both)
    (fun a => regionSlices_disjoint r _ _ _ _ valid a (fits i) p ⟨both.2,both.1⟩)

theorem child_preserves_word {base : Addr} {c : Resources base} {i j t}
    (ready : Ready c.cpu i t) (result : SerialResult t (native t)) (other : j ≠ i) (hi : Bool) :
    readLimbs (native t).mem (coefficient (destination c.cpu) j hi).base =
      readLimbs t.mem (coefficient (destination c.cpu) j hi).base := by
  apply read_words_same _ _ _ rfl
    (Crypto.BlsFp2SubStandard.RISCV64.lane_valid rfl (lane_valid rfl c.outExtent j) hi)
  intro p hit
  have inLane := Crypto.BlsFp2SubStandard.RISCV64.lane_inside rfl (lane_valid rfl c.outExtent j) hi hit
  exact child_keeps ready result (fun work => c.stackSepOut p
    ⟨regionSlice_inside _ 0 32 c.stackReadable.extent (by change 32 ≤ 64; decide) p work,
      lane_inside rfl c.outExtent j inLane⟩)
    (fun out => disjoint_lanes c.outExtent rfl other p ⟨inLane, out⟩)

theorem cross_mem (s t : CPU) (i : Fin 3) : (invoked s.pc i (expansion i t)).mem = t.mem := by
  change ((expansion i t).put 1#5 (resume s.pc i)).mem = _
  rw [Crypto.RISCV64.memory_put, (expansion_facts i t).1]

theorem returned_mem (t : CPU) : (returned t).mem = t.mem := by
  simp [returned, Crypto.RISCV64.memory_put]

attribute [local irreducible] Crypto.BlsFp2SubStandard.RISCV64.native lowEntry

theorem Run.words {base : Addr} (c : Resources base) (r : Run c.cpu) (i : Fin 3) (hi : Bool) :
    readLimbs (finish c.cpu).mem (coefficient (destination c.cpu) i hi).base = sum c.cpu i hi := by
  unfold finish
  rw [returned_mem]
  fin_cases i
  · rw [child_preserves_word r.high r.res2 (by decide)]
    unfold highEntry highReady
    rw [cross_mem, child_preserves_word r.mid r.res1 (by decide)]
    unfold midEntry midReady
    rw [cross_mem]
    exact child_words r.low r.in0 r.res0 c.leftReadable.extent c.rightReadable.extent hi
  · rw [child_preserves_word r.high r.res2 (by decide)]
    unfold highEntry highReady
    rw [cross_mem]
    exact child_words r.mid r.in1 r.res1 c.leftReadable.extent c.rightReadable.extent hi
  · exact child_words r.high r.in2 r.res2 c.leftReadable.extent c.rightReadable.extent hi

theorem Run.frame {base : Addr} (c : Resources base) (r : Run c.cpu) (p : Addr)
    (out : ¬ (scope c.cpu).exclusive p) : (finish c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have noStack : ¬ (lower c.cpu).Contains p := fun h => out (.inl
    (regionSlice_inside _ 0 32 c.stackReadable.extent (by change 32 ≤ 64; decide) p h))
  have noOut (i : Fin 3) : ¬ (lane (destination c.cpu) i).Contains p :=
    fun h => out (.inr (lane_inside rfl c.outExtent i h))
  unfold finish
  rw [returned_mem, child_keeps r.high r.res2 noStack (noOut 2)]
  unfold highEntry highReady
  rw [cross_mem, child_keeps r.mid r.res1 noStack (noOut 1)]
  unfold midEntry midReady
  rw [cross_mem, child_keeps r.low r.res0 noStack (noOut 0)]
  unfold lowEntry invoked
  change ((entered c.cpu).put 1#5 (resume c.cpu.pc 0)).mem.cells p = _
  rw [Crypto.RISCV64.memory_put]
  exact entry_unchanged c (fun h => out (.inl
    (regionSlice_inside _ 32 32 c.stackReadable.extent (by change 64 ≤ 64; decide) p h)))

end Crypto.BlsFp6SubStandard.RISCV64
