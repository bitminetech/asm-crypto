import Proofs.BlsFp6Mul.Commit
import Proofs.BlsFp6Mul.ARMCode
import Proofs.BlsFp6Mul.X86Code
import Proofs.BlsFp6Mul.RISCVCode
import Proofs.BlsFp12Conjugate.ARMCopy
import Proofs.BlsFp12Conjugate.X86Copy
import Proofs.BlsFp12Conjugate.RISCVCopy

namespace Crypto.BlsFp6Mul

open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (copiedRegion slice slice_valid slice_inside)
open Crypto.BlsFp6Neg (fullRegion)

theorem copy_source_valid {l : Layout} (v : l.Valid) : (copiedRegion (workAddress l 5) 36).Valid :=
  slice_valid (workRegion l) 480 288 v.work (by change _ ≤ 768; decide) (by decide)

theorem copy_separate {l : Layout} (v : l.Valid) :
    (copiedRegion l.result 36).Disjoint (copiedRegion (workAddress l 5) 36) := by
  intro p ⟨dst, src⟩
  exact v.workResult p
    ⟨slice_inside (workRegion l) 480 288 v.work (by change _ ≤ 768; decide) (by decide) p src, dst⟩

namespace ARM64

open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget copy_prefix)
open Crypto.ARM64.Imported (runDecoded)

theorem copy_effect {l : Layout} (v : l.Valid) (s : Arm64.State)
    (source : pairSource s = workAddress l 5) (target : pairTarget s = l.result)
    (readable : ∀ i : Fin 36, s.mem.canRead (pairSource s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writable : ∀ i : Fin 36, s.mem.canWrite (pairTarget s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (runDecoded copy s).mem = commit l s.mem := by
  have copied := copy_prefix s (target.symm ▸ v.result) (source.symm ▸ copy_source_valid v)
    (Or.inr (by rw [source, target]; exact copy_separate v)) readable writable 18 (by decide)
  have memory := copied.memory
  rw [source, target] at memory
  exact memory

end ARM64

namespace X86_64

open X86
open Crypto.BlsFp12Conjugate.X86_64 (src dst copy_prefix)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)

theorem copy_effect {l : Layout} (v : l.Valid) (s : Cpu) (live : s.ms = none)
    (source : src s = workAddress l 5) (target : dst s = l.result) :
    byteView (execute copy s).mem = commit l (byteView s.mem) := by
  have copied := copy_prefix s live (target.symm ▸ v.result) (source.symm ▸ copy_source_valid v)
    (Or.inr (by rw [source, target]; exact copy_separate v)) 36 (by decide)
  have h := copied.memory
  rw [source, target] at h
  exact h

end X86_64

namespace RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.BlsFp12Conjugate.RISCV64 (source target runCopy copy_prefix_effect)

theorem copy_effect {l : Layout} (v : l.Valid) (s : CPU) (count : s.reg 7#5 = 36#64)
    (src : source s = workAddress l 5) (dst : target s = l.result) :
    (runCopy s 36).mem = commit l s.mem ∧ (runCopy s 36).pc = s.pc + 18#64 := by
  have copied := copy_prefix_effect s count (dst.symm ▸ v.result) (src.symm ▸ copy_source_valid v)
    (Or.inr (by rw [src, dst]; exact copy_separate v)) 36 (by decide)
  have memory := copied.memory
  rw [src, dst] at memory
  exact ⟨memory, copied.pc⟩

end RISCV64
end Crypto.BlsFp6Mul
