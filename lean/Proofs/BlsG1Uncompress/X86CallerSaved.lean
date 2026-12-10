import Proofs.BlsG1Uncompress.X86CallerBeforeOutput
import Proofs.BlsG1Uncompress.X86CallerReturn

set_option maxRecDepth 20000
namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase savedOffset)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem caller_saved_byte {fast : Bool} {base : Val} {rights : Authority} {s : Cpu}
    (res : CallerResources fast base rights s) (i : Fin 6) (j : Nat) (bound : j < 8) :
    (regionSlice (callerFrame s) 1320 48).Contains
      (savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j) := by
  have valid := caller_frame_valid res
  have window : (regionSlice (callerFrame s) 1320 48).Valid :=
    regionSlice_valid _ _ _ valid (by change _ ≤ 1368; decide)
  have ij : savedOffset i + j < 48 := by
    fin_cases i <;> simp [savedOffset] <;> omega
  have p : savedBase s + BitVec.ofNat 64 (savedOffset i) + BitVec.ofNat 64 j =
      (regionSlice (callerFrame s) 1320 48).base + BitVec.ofNat 64 (savedOffset i + j) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    congr 2
    change s.regs.get .rsp - 48#64 = s.regs.get .rsp - 1368#64 + 1320#64
    bv_omega
  rw [p]
  exact caller_region_contains_offset _ window _ ij

theorem before_output_saved_word {fast : Bool} {base : Val} {rights : Authority} {s t : Cpu}
    (res : CallerResources fast base rights s) (kept : BeforeOutput s t) (i : Fin 6) :
    t.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
    (pushedMemory s 6).readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) := by
  change t.mem.readN _ 8 = (pushedMemory s 6).readN _ 8
  apply Mem.readN_congr
  intro j bound
  apply kept.memory
  exact fun hit => regionSlices_disjoint _ 0 1320 1320 48 (caller_frame_valid res)
    (by decide) (by change _ ≤ 1368; decide) _ ⟨hit, caller_saved_byte res i j bound⟩

end Crypto.BlsG1Uncompress.X86_64
